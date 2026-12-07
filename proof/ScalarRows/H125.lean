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
/-- Fully split scalar CSR row 146146, above 950617. -/
theorem row_146146 : ordinaryPi (FullData.A.row (146146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 950617) := ⟨Elkies28.K28Z027.datum444.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146146 : Fin 149155) 950617
    Elkies28.K28Z027.datum444.translatedRoot Elkies28.K28Z027.datum445.translatedRoot Elkies28.K28Z027.datum446.translatedRoot
    Elkies28.K28Z027.datum444.exponent Elkies28.K28Z027.datum445.exponent Elkies28.K28Z027.datum446.exponent
    Elkies28.K28Z027.datum444.root Elkies28.K28Z027.datum445.root Elkies28.K28Z027.datum446.root
    74861 74862 74863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum444 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum444 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum444 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum445 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum445 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum445 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum446 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum446 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum446 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146146) =
      [(74861, 2), (74862, 2), (74863, 2)])

/-- Fully split scalar CSR row 146147, above 950633. -/
theorem row_146147 : ordinaryPi (FullData.A.row (146147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 950633) := ⟨Elkies28.K28Z027.datum447.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146147 : Fin 149155) 950633
    Elkies28.K28Z027.datum447.translatedRoot Elkies28.K28Z027.datum448.translatedRoot Elkies28.K28Z027.datum449.translatedRoot
    Elkies28.K28Z027.datum447.exponent Elkies28.K28Z027.datum448.exponent Elkies28.K28Z027.datum449.exponent
    Elkies28.K28Z027.datum447.root Elkies28.K28Z027.datum448.root Elkies28.K28Z027.datum449.root
    74864 74865 74866
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum447 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum447 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum447 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum448 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum448 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum448 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum449 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum449 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum449 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74866, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146147) =
      [(74864, 2), (74865, 2), (74866, 2)])

/-- Fully split scalar CSR row 146148, above 950921. -/
theorem row_146148 : ordinaryPi (FullData.A.row (146148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 950921) := ⟨Elkies28.K28Z027.datum470.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146148 : Fin 149155) 950921
    Elkies28.K28Z027.datum470.translatedRoot Elkies28.K28Z027.datum471.translatedRoot Elkies28.K28Z027.datum472.translatedRoot
    Elkies28.K28Z027.datum470.exponent Elkies28.K28Z027.datum471.exponent Elkies28.K28Z027.datum472.exponent
    Elkies28.K28Z027.datum470.root Elkies28.K28Z027.datum471.root Elkies28.K28Z027.datum472.root
    74887 74888 74889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum470 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum470 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum470 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum471 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum471 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum471 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum472 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum472 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum472 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146148) =
      [(74887, 2), (74888, 2), (74889, 2)])

/-- Fully split scalar CSR row 146149, above 950953. -/
theorem row_146149 : ordinaryPi (FullData.A.row (146149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 950953) := ⟨Elkies28.K28Z027.datum476.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146149 : Fin 149155) 950953
    Elkies28.K28Z027.datum476.translatedRoot Elkies28.K28Z027.datum477.translatedRoot Elkies28.K28Z027.datum478.translatedRoot
    Elkies28.K28Z027.datum476.exponent Elkies28.K28Z027.datum477.exponent Elkies28.K28Z027.datum478.exponent
    Elkies28.K28Z027.datum476.root Elkies28.K28Z027.datum477.root Elkies28.K28Z027.datum478.root
    74893 74894 74895
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum476 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum476 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum476 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum477 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum477 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum477 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum478 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum478 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum478 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74895, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146149) =
      [(74893, 2), (74894, 2), (74895, 2)])

/-- Fully split scalar CSR row 146150, above 950993. -/
theorem row_146150 : ordinaryPi (FullData.A.row (146150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 950993) := ⟨Elkies28.K28Z027.datum480.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146150 : Fin 149155) 950993
    Elkies28.K28Z027.datum480.translatedRoot Elkies28.K28Z027.datum481.translatedRoot Elkies28.K28Z027.datum482.translatedRoot
    Elkies28.K28Z027.datum480.exponent Elkies28.K28Z027.datum481.exponent Elkies28.K28Z027.datum482.exponent
    Elkies28.K28Z027.datum480.root Elkies28.K28Z027.datum481.root Elkies28.K28Z027.datum482.root
    74897 74898 74899
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum480 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum480 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum480 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum481 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum481 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum481 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum482 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum482 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum482 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74899, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146150) =
      [(74897, 2), (74898, 2), (74899, 2)])

/-- Fully split scalar CSR row 146151, above 951079. -/
theorem row_146151 : ordinaryPi (FullData.A.row (146151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 951079) := ⟨Elkies28.K28Z027.datum486.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146151 : Fin 149155) 951079
    Elkies28.K28Z027.datum486.translatedRoot Elkies28.K28Z027.datum487.translatedRoot Elkies28.K28Z027.datum488.translatedRoot
    Elkies28.K28Z027.datum486.exponent Elkies28.K28Z027.datum487.exponent Elkies28.K28Z027.datum488.exponent
    Elkies28.K28Z027.datum486.root Elkies28.K28Z027.datum487.root Elkies28.K28Z027.datum488.root
    74903 74904 74905
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum486 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum486 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum486 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum487 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum487 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum487 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum488 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum488 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum488 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74905, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146151) =
      [(74903, 2), (74904, 2), (74905, 2)])

/-- Fully split scalar CSR row 146152, above 951161. -/
theorem row_146152 : ordinaryPi (FullData.A.row (146152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 951161) := ⟨Elkies28.K28Z027.datum496.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146152 : Fin 149155) 951161
    Elkies28.K28Z027.datum496.translatedRoot Elkies28.K28Z027.datum497.translatedRoot Elkies28.K28Z027.datum498.translatedRoot
    Elkies28.K28Z027.datum496.exponent Elkies28.K28Z027.datum497.exponent Elkies28.K28Z027.datum498.exponent
    Elkies28.K28Z027.datum496.root Elkies28.K28Z027.datum497.root Elkies28.K28Z027.datum498.root
    74913 74914 74915
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum496 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum496 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum496 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum497 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum497 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum497 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum498 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum498 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum498 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74915, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146152) =
      [(74913, 2), (74914, 2), (74915, 2)])

/-- Fully split scalar CSR row 146153, above 951389. -/
theorem row_146153 : ordinaryPi (FullData.A.row (146153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 951389) := ⟨Elkies28.K28Z027.datum505.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146153 : Fin 149155) 951389
    Elkies28.K28Z027.datum505.translatedRoot Elkies28.K28Z027.datum506.translatedRoot Elkies28.K28Z027.datum507.translatedRoot
    Elkies28.K28Z027.datum505.exponent Elkies28.K28Z027.datum506.exponent Elkies28.K28Z027.datum507.exponent
    Elkies28.K28Z027.datum505.root Elkies28.K28Z027.datum506.root Elkies28.K28Z027.datum507.root
    74922 74923 74924
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum505 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum505 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum505 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum506 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum506 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum506 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum507 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum507 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum507 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74924, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146153) =
      [(74922, 2), (74923, 2), (74924, 2)])

/-- Fully split scalar CSR row 146154, above 951469. -/
theorem row_146154 : ordinaryPi (FullData.A.row (146154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 951469) := ⟨Elkies28.K28Z027.datum512.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146154 : Fin 149155) 951469
    Elkies28.K28Z027.datum512.translatedRoot Elkies28.K28Z027.datum513.translatedRoot Elkies28.K28Z027.datum514.translatedRoot
    Elkies28.K28Z027.datum512.exponent Elkies28.K28Z027.datum513.exponent Elkies28.K28Z027.datum514.exponent
    Elkies28.K28Z027.datum512.root Elkies28.K28Z027.datum513.root Elkies28.K28Z027.datum514.root
    74929 74930 74931
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum512 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum512 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum512 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum513 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum513 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum513 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum514 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum514 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum514 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74931, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146154) =
      [(74929, 2), (74930, 2), (74931, 2)])

/-- Fully split scalar CSR row 146155, above 951893. -/
theorem row_146155 : ordinaryPi (FullData.A.row (146155 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 951893) := ⟨Elkies28.K28Z027.datum535.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146155 : Fin 149155) 951893
    Elkies28.K28Z027.datum535.translatedRoot Elkies28.K28Z027.datum536.translatedRoot Elkies28.K28Z027.datum537.translatedRoot
    Elkies28.K28Z027.datum535.exponent Elkies28.K28Z027.datum536.exponent Elkies28.K28Z027.datum537.exponent
    Elkies28.K28Z027.datum535.root Elkies28.K28Z027.datum536.root Elkies28.K28Z027.datum537.root
    74952 74953 74954
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum535 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum535 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum535 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum536 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum536 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum536 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum537 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum537 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum537 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74954, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146155) =
      [(74952, 2), (74953, 2), (74954, 2)])

/-- Fully split scalar CSR row 146156, above 951941. -/
theorem row_146156 : ordinaryPi (FullData.A.row (146156 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 951941) := ⟨Elkies28.K28Z027.datum538.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146156 : Fin 149155) 951941
    Elkies28.K28Z027.datum538.translatedRoot Elkies28.K28Z027.datum539.translatedRoot Elkies28.K28Z027.datum540.translatedRoot
    Elkies28.K28Z027.datum538.exponent Elkies28.K28Z027.datum539.exponent Elkies28.K28Z027.datum540.exponent
    Elkies28.K28Z027.datum538.root Elkies28.K28Z027.datum539.root Elkies28.K28Z027.datum540.root
    74955 74956 74957
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum538 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum538 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum538 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum539 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum539 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum539 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum540 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum540 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum540 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum540 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum540 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74957, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146156) =
      [(74955, 2), (74956, 2), (74957, 2)])

/-- Fully split scalar CSR row 146157, above 951997. -/
theorem row_146157 : ordinaryPi (FullData.A.row (146157 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 951997) := ⟨Elkies28.K28Z027.datum544.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146157 : Fin 149155) 951997
    Elkies28.K28Z027.datum544.translatedRoot Elkies28.K28Z027.datum545.translatedRoot Elkies28.K28Z027.datum546.translatedRoot
    Elkies28.K28Z027.datum544.exponent Elkies28.K28Z027.datum545.exponent Elkies28.K28Z027.datum546.exponent
    Elkies28.K28Z027.datum544.root Elkies28.K28Z027.datum545.root Elkies28.K28Z027.datum546.root
    74961 74962 74963
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum544 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum544 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum544 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum545 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum545 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum545 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum546 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum546 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum546 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74963, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146157) =
      [(74961, 2), (74962, 2), (74963, 2)])

/-- Fully split scalar CSR row 146158, above 952111. -/
theorem row_146158 : ordinaryPi (FullData.A.row (146158 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952111) := ⟨Elkies28.K28Z027.datum551.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146158 : Fin 149155) 952111
    Elkies28.K28Z027.datum551.translatedRoot Elkies28.K28Z027.datum552.translatedRoot Elkies28.K28Z027.datum553.translatedRoot
    Elkies28.K28Z027.datum551.exponent Elkies28.K28Z027.datum552.exponent Elkies28.K28Z027.datum553.exponent
    Elkies28.K28Z027.datum551.root Elkies28.K28Z027.datum552.root Elkies28.K28Z027.datum553.root
    74968 74969 74970
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum551 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum551 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum551 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum552 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum552 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum552 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum553 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum553 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum553 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74970, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146158) =
      [(74968, 2), (74969, 2), (74970, 2)])

/-- Fully split scalar CSR row 146159, above 952117. -/
theorem row_146159 : ordinaryPi (FullData.A.row (146159 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952117) := ⟨Elkies28.K28Z027.datum554.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146159 : Fin 149155) 952117
    Elkies28.K28Z027.datum554.translatedRoot Elkies28.K28Z027.datum555.translatedRoot Elkies28.K28Z027.datum556.translatedRoot
    Elkies28.K28Z027.datum554.exponent Elkies28.K28Z027.datum555.exponent Elkies28.K28Z027.datum556.exponent
    Elkies28.K28Z027.datum554.root Elkies28.K28Z027.datum555.root Elkies28.K28Z027.datum556.root
    74971 74972 74973
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum554 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum554 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum554 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum555 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum555 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum555 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum556 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum556 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum556 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74973, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146159) =
      [(74971, 2), (74972, 2), (74973, 2)])

/-- Fully split scalar CSR row 146160, above 952163. -/
theorem row_146160 : ordinaryPi (FullData.A.row (146160 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952163) := ⟨Elkies28.K28Z027.datum560.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146160 : Fin 149155) 952163
    Elkies28.K28Z027.datum560.translatedRoot Elkies28.K28Z027.datum561.translatedRoot Elkies28.K28Z027.datum562.translatedRoot
    Elkies28.K28Z027.datum560.exponent Elkies28.K28Z027.datum561.exponent Elkies28.K28Z027.datum562.exponent
    Elkies28.K28Z027.datum560.root Elkies28.K28Z027.datum561.root Elkies28.K28Z027.datum562.root
    74977 74978 74979
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum560 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum560 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum560 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum561 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum561 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum561 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum562 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum562 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum562 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74979, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146160) =
      [(74977, 2), (74978, 2), (74979, 2)])

/-- Fully split scalar CSR row 146161, above 952183. -/
theorem row_146161 : ordinaryPi (FullData.A.row (146161 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952183) := ⟨Elkies28.K28Z027.datum564.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146161 : Fin 149155) 952183
    Elkies28.K28Z027.datum564.translatedRoot Elkies28.K28Z027.datum565.translatedRoot Elkies28.K28Z027.datum566.translatedRoot
    Elkies28.K28Z027.datum564.exponent Elkies28.K28Z027.datum565.exponent Elkies28.K28Z027.datum566.exponent
    Elkies28.K28Z027.datum564.root Elkies28.K28Z027.datum565.root Elkies28.K28Z027.datum566.root
    74981 74982 74983
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum564 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum564 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum564 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum565 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum565 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum565 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum566 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum566 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum566 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74983, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146161) =
      [(74981, 2), (74982, 2), (74983, 2)])

/-- Fully split scalar CSR row 146162, above 952219. -/
theorem row_146162 : ordinaryPi (FullData.A.row (146162 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952219) := ⟨Elkies28.K28Z027.datum567.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146162 : Fin 149155) 952219
    Elkies28.K28Z027.datum567.translatedRoot Elkies28.K28Z027.datum568.translatedRoot Elkies28.K28Z027.datum569.translatedRoot
    Elkies28.K28Z027.datum567.exponent Elkies28.K28Z027.datum568.exponent Elkies28.K28Z027.datum569.exponent
    Elkies28.K28Z027.datum567.root Elkies28.K28Z027.datum568.root Elkies28.K28Z027.datum569.root
    74984 74985 74986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum567 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum567 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum567 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum568 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum568 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum568 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum569 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum569 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum569 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146162) =
      [(74984, 2), (74985, 2), (74986, 2)])

/-- Fully split scalar CSR row 146163, above 952253. -/
theorem row_146163 : ordinaryPi (FullData.A.row (146163 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952253) := ⟨Elkies28.K28Z027.datum571.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146163 : Fin 149155) 952253
    Elkies28.K28Z027.datum571.translatedRoot Elkies28.K28Z027.datum572.translatedRoot Elkies28.K28Z027.datum573.translatedRoot
    Elkies28.K28Z027.datum571.exponent Elkies28.K28Z027.datum572.exponent Elkies28.K28Z027.datum573.exponent
    Elkies28.K28Z027.datum571.root Elkies28.K28Z027.datum572.root Elkies28.K28Z027.datum573.root
    74988 74989 74990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum571 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum571 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum571 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum572 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum572 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum572 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum573 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum573 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum573 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146163) =
      [(74988, 2), (74989, 2), (74990, 2)])

/-- Fully split scalar CSR row 146164, above 952291. -/
theorem row_146164 : ordinaryPi (FullData.A.row (146164 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952291) := ⟨Elkies28.K28Z027.datum576.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146164 : Fin 149155) 952291
    Elkies28.K28Z027.datum576.translatedRoot Elkies28.K28Z027.datum577.translatedRoot Elkies28.K28Z027.datum578.translatedRoot
    Elkies28.K28Z027.datum576.exponent Elkies28.K28Z027.datum577.exponent Elkies28.K28Z027.datum578.exponent
    Elkies28.K28Z027.datum576.root Elkies28.K28Z027.datum577.root Elkies28.K28Z027.datum578.root
    74993 74994 74995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum576 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum576 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum576 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum577 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum577 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum577 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum578 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum578 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum578 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146164) =
      [(74993, 2), (74994, 2), (74995, 2)])

/-- Fully split scalar CSR row 146165, above 952429. -/
theorem row_146165 : ordinaryPi (FullData.A.row (146165 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952429) := ⟨Elkies28.K28Z027.datum583.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146165 : Fin 149155) 952429
    Elkies28.K28Z027.datum583.translatedRoot Elkies28.K28Z027.datum584.translatedRoot Elkies28.K28Z027.datum585.translatedRoot
    Elkies28.K28Z027.datum583.exponent Elkies28.K28Z027.datum584.exponent Elkies28.K28Z027.datum585.exponent
    Elkies28.K28Z027.datum583.root Elkies28.K28Z027.datum584.root Elkies28.K28Z027.datum585.root
    75000 75001 75002
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum583 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum583 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum583 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum584 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum584 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum584 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum585 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum585 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum585 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75002, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146165) =
      [(75000, 2), (75001, 2), (75002, 2)])

/-- Fully split scalar CSR row 146166, above 952481. -/
theorem row_146166 : ordinaryPi (FullData.A.row (146166 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952481) := ⟨Elkies28.K28Z027.datum587.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146166 : Fin 149155) 952481
    Elkies28.K28Z027.datum587.translatedRoot Elkies28.K28Z027.datum588.translatedRoot Elkies28.K28Z027.datum589.translatedRoot
    Elkies28.K28Z027.datum587.exponent Elkies28.K28Z027.datum588.exponent Elkies28.K28Z027.datum589.exponent
    Elkies28.K28Z027.datum587.root Elkies28.K28Z027.datum588.root Elkies28.K28Z027.datum589.root
    75004 75005 75006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum587 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum587 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum587 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum588 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum588 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum588 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum589 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum589 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum589 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146166) =
      [(75004, 2), (75005, 2), (75006, 2)])

/-- Fully split scalar CSR row 146167, above 952487. -/
theorem row_146167 : ordinaryPi (FullData.A.row (146167 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952487) := ⟨Elkies28.K28Z027.datum590.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146167 : Fin 149155) 952487
    Elkies28.K28Z027.datum590.translatedRoot Elkies28.K28Z027.datum591.translatedRoot Elkies28.K28Z027.datum592.translatedRoot
    Elkies28.K28Z027.datum590.exponent Elkies28.K28Z027.datum591.exponent Elkies28.K28Z027.datum592.exponent
    Elkies28.K28Z027.datum590.root Elkies28.K28Z027.datum591.root Elkies28.K28Z027.datum592.root
    75007 75008 75009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum590 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum590 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum590 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum591 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum591 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum591 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum592 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum592 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum592 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146167) =
      [(75007, 2), (75008, 2), (75009, 2)])

/-- Fully split scalar CSR row 146168, above 952507. -/
theorem row_146168 : ordinaryPi (FullData.A.row (146168 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952507) := ⟨Elkies28.K28Z027.datum593.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146168 : Fin 149155) 952507
    Elkies28.K28Z027.datum593.translatedRoot Elkies28.K28Z027.datum594.translatedRoot Elkies28.K28Z027.datum595.translatedRoot
    Elkies28.K28Z027.datum593.exponent Elkies28.K28Z027.datum594.exponent Elkies28.K28Z027.datum595.exponent
    Elkies28.K28Z027.datum593.root Elkies28.K28Z027.datum594.root Elkies28.K28Z027.datum595.root
    75010 75011 75012
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum593 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum593 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum593 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum594 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum594 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum594 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum595 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum595 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum595 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75012, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146168) =
      [(75010, 2), (75011, 2), (75012, 2)])

/-- Fully split scalar CSR row 146169, above 952753. -/
theorem row_146169 : ordinaryPi (FullData.A.row (146169 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952753) := ⟨Elkies28.K28Z027.datum607.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146169 : Fin 149155) 952753
    Elkies28.K28Z027.datum607.translatedRoot Elkies28.K28Z027.datum608.translatedRoot Elkies28.K28Z027.datum609.translatedRoot
    Elkies28.K28Z027.datum607.exponent Elkies28.K28Z027.datum608.exponent Elkies28.K28Z027.datum609.exponent
    Elkies28.K28Z027.datum607.root Elkies28.K28Z027.datum608.root Elkies28.K28Z027.datum609.root
    75024 75025 75026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum607 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum607 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum607 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum608 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum608 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum608 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum609 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum609 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum609 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146169) =
      [(75024, 2), (75025, 2), (75026, 2)])

/-- Fully split scalar CSR row 146170, above 952811. -/
theorem row_146170 : ordinaryPi (FullData.A.row (146170 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952811) := ⟨Elkies28.K28Z027.datum610.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146170 : Fin 149155) 952811
    Elkies28.K28Z027.datum610.translatedRoot Elkies28.K28Z027.datum611.translatedRoot Elkies28.K28Z027.datum612.translatedRoot
    Elkies28.K28Z027.datum610.exponent Elkies28.K28Z027.datum611.exponent Elkies28.K28Z027.datum612.exponent
    Elkies28.K28Z027.datum610.root Elkies28.K28Z027.datum611.root Elkies28.K28Z027.datum612.root
    75027 75028 75029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum610 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum610 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum610 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum611 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum611 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum611 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum612 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum612 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum612 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146170) =
      [(75027, 2), (75028, 2), (75029, 2)])

/-- Fully split scalar CSR row 146171, above 952859. -/
theorem row_146171 : ordinaryPi (FullData.A.row (146171 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952859) := ⟨Elkies28.K28Z027.datum616.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146171 : Fin 149155) 952859
    Elkies28.K28Z027.datum616.translatedRoot Elkies28.K28Z027.datum617.translatedRoot Elkies28.K28Z027.datum618.translatedRoot
    Elkies28.K28Z027.datum616.exponent Elkies28.K28Z027.datum617.exponent Elkies28.K28Z027.datum618.exponent
    Elkies28.K28Z027.datum616.root Elkies28.K28Z027.datum617.root Elkies28.K28Z027.datum618.root
    75033 75034 75035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum616 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum616 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum616 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum617 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum617 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum617 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum618 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum618 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum618 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146171) =
      [(75033, 2), (75034, 2), (75035, 2)])

/-- Fully split scalar CSR row 146172, above 952873. -/
theorem row_146172 : ordinaryPi (FullData.A.row (146172 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952873) := ⟨Elkies28.K28Z027.datum619.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146172 : Fin 149155) 952873
    Elkies28.K28Z027.datum619.translatedRoot Elkies28.K28Z027.datum620.translatedRoot Elkies28.K28Z027.datum621.translatedRoot
    Elkies28.K28Z027.datum619.exponent Elkies28.K28Z027.datum620.exponent Elkies28.K28Z027.datum621.exponent
    Elkies28.K28Z027.datum619.root Elkies28.K28Z027.datum620.root Elkies28.K28Z027.datum621.root
    75036 75037 75038
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum619 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum619 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum619 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum620 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum620 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum620 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum621 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum621 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum621 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75038, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146172) =
      [(75036, 2), (75037, 2), (75038, 2)])

/-- Fully split scalar CSR row 146173, above 952943. -/
theorem row_146173 : ordinaryPi (FullData.A.row (146173 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952943) := ⟨Elkies28.K28Z027.datum625.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146173 : Fin 149155) 952943
    Elkies28.K28Z027.datum625.translatedRoot Elkies28.K28Z027.datum626.translatedRoot Elkies28.K28Z027.datum627.translatedRoot
    Elkies28.K28Z027.datum625.exponent Elkies28.K28Z027.datum626.exponent Elkies28.K28Z027.datum627.exponent
    Elkies28.K28Z027.datum625.root Elkies28.K28Z027.datum626.root Elkies28.K28Z027.datum627.root
    75042 75043 75044
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum625 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum625 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum625 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum626 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum626 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum626 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum627 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum627 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum627 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75044, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146173) =
      [(75042, 2), (75043, 2), (75044, 2)])

/-- Fully split scalar CSR row 146174, above 952967. -/
theorem row_146174 : ordinaryPi (FullData.A.row (146174 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 952967) := ⟨Elkies28.K28Z027.datum629.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146174 : Fin 149155) 952967
    Elkies28.K28Z027.datum629.translatedRoot Elkies28.K28Z027.datum630.translatedRoot Elkies28.K28Z027.datum631.translatedRoot
    Elkies28.K28Z027.datum629.exponent Elkies28.K28Z027.datum630.exponent Elkies28.K28Z027.datum631.exponent
    Elkies28.K28Z027.datum629.root Elkies28.K28Z027.datum630.root Elkies28.K28Z027.datum631.root
    75046 75047 75048
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum629 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum629 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum629 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum630 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum630 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum630 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum631 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum631 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum631 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75048, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146174) =
      [(75046, 2), (75047, 2), (75048, 2)])

/-- Fully split scalar CSR row 146175, above 953081. -/
theorem row_146175 : ordinaryPi (FullData.A.row (146175 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 953081) := ⟨Elkies28.K28Z027.datum637.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146175 : Fin 149155) 953081
    Elkies28.K28Z027.datum637.translatedRoot Elkies28.K28Z027.datum638.translatedRoot Elkies28.K28Z027.datum639.translatedRoot
    Elkies28.K28Z027.datum637.exponent Elkies28.K28Z027.datum638.exponent Elkies28.K28Z027.datum639.exponent
    Elkies28.K28Z027.datum637.root Elkies28.K28Z027.datum638.root Elkies28.K28Z027.datum639.root
    75054 75055 75056
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum637 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum637 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum637 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum638 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum638 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum638 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum639 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum639 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum639 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75056, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146175) =
      [(75054, 2), (75055, 2), (75056, 2)])

/-- Fully split scalar CSR row 146176, above 953237. -/
theorem row_146176 : ordinaryPi (FullData.A.row (146176 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 953237) := ⟨Elkies28.K28Z027.datum644.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146176 : Fin 149155) 953237
    Elkies28.K28Z027.datum644.translatedRoot Elkies28.K28Z027.datum645.translatedRoot Elkies28.K28Z027.datum646.translatedRoot
    Elkies28.K28Z027.datum644.exponent Elkies28.K28Z027.datum645.exponent Elkies28.K28Z027.datum646.exponent
    Elkies28.K28Z027.datum644.root Elkies28.K28Z027.datum645.root Elkies28.K28Z027.datum646.root
    75061 75062 75063
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum644 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum644 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum644 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum645 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum645 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum645 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum646 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum646 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum646 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75063, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146176) =
      [(75061, 2), (75062, 2), (75063, 2)])

/-- Fully split scalar CSR row 146177, above 953297. -/
theorem row_146177 : ordinaryPi (FullData.A.row (146177 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 953297) := ⟨Elkies28.K28Z027.datum650.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146177 : Fin 149155) 953297
    Elkies28.K28Z027.datum650.translatedRoot Elkies28.K28Z027.datum651.translatedRoot Elkies28.K28Z027.datum652.translatedRoot
    Elkies28.K28Z027.datum650.exponent Elkies28.K28Z027.datum651.exponent Elkies28.K28Z027.datum652.exponent
    Elkies28.K28Z027.datum650.root Elkies28.K28Z027.datum651.root Elkies28.K28Z027.datum652.root
    75067 75068 75069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum650 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum650 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum650 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum651 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum651 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum651 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum652 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum652 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum652 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146177) =
      [(75067, 2), (75068, 2), (75069, 2)])

/-- Fully split scalar CSR row 146178, above 953437. -/
theorem row_146178 : ordinaryPi (FullData.A.row (146178 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 953437) := ⟨Elkies28.K28Z027.datum656.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146178 : Fin 149155) 953437
    Elkies28.K28Z027.datum656.translatedRoot Elkies28.K28Z027.datum657.translatedRoot Elkies28.K28Z027.datum658.translatedRoot
    Elkies28.K28Z027.datum656.exponent Elkies28.K28Z027.datum657.exponent Elkies28.K28Z027.datum658.exponent
    Elkies28.K28Z027.datum656.root Elkies28.K28Z027.datum657.root Elkies28.K28Z027.datum658.root
    75073 75074 75075
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum656 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum656 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum656 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum657 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum657 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum657 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum658 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum658 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum658 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75075, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146178) =
      [(75073, 2), (75074, 2), (75075, 2)])

/-- Fully split scalar CSR row 146179, above 953539. -/
theorem row_146179 : ordinaryPi (FullData.A.row (146179 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 953539) := ⟨Elkies28.K28Z027.datum666.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146179 : Fin 149155) 953539
    Elkies28.K28Z027.datum666.translatedRoot Elkies28.K28Z027.datum667.translatedRoot Elkies28.K28Z027.datum668.translatedRoot
    Elkies28.K28Z027.datum666.exponent Elkies28.K28Z027.datum667.exponent Elkies28.K28Z027.datum668.exponent
    Elkies28.K28Z027.datum666.root Elkies28.K28Z027.datum667.root Elkies28.K28Z027.datum668.root
    75083 75084 75085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum666 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum666 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum666 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum667 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum667 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum667 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum668 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum668 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum668 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146179) =
      [(75083, 2), (75084, 2), (75085, 2)])

/-- Fully split scalar CSR row 146180, above 953551. -/
theorem row_146180 : ordinaryPi (FullData.A.row (146180 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 953551) := ⟨Elkies28.K28Z027.datum670.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146180 : Fin 149155) 953551
    Elkies28.K28Z027.datum670.translatedRoot Elkies28.K28Z027.datum671.translatedRoot Elkies28.K28Z027.datum672.translatedRoot
    Elkies28.K28Z027.datum670.exponent Elkies28.K28Z027.datum671.exponent Elkies28.K28Z027.datum672.exponent
    Elkies28.K28Z027.datum670.root Elkies28.K28Z027.datum671.root Elkies28.K28Z027.datum672.root
    75087 75088 75089
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum670 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum670 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum670 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum671 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum671 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum671 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum672 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum672 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum672 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75089, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146180) =
      [(75087, 2), (75088, 2), (75089, 2)])

/-- Fully split scalar CSR row 146181, above 953671. -/
theorem row_146181 : ordinaryPi (FullData.A.row (146181 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 953671) := ⟨Elkies28.K28Z027.datum677.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146181 : Fin 149155) 953671
    Elkies28.K28Z027.datum677.translatedRoot Elkies28.K28Z027.datum678.translatedRoot Elkies28.K28Z027.datum679.translatedRoot
    Elkies28.K28Z027.datum677.exponent Elkies28.K28Z027.datum678.exponent Elkies28.K28Z027.datum679.exponent
    Elkies28.K28Z027.datum677.root Elkies28.K28Z027.datum678.root Elkies28.K28Z027.datum679.root
    75094 75095 75096
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum677 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum677 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum677 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum678 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum678 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum678 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum679 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum679 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum679 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75096, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146181) =
      [(75094, 2), (75095, 2), (75096, 2)])

/-- Fully split scalar CSR row 146182, above 953941. -/
theorem row_146182 : ordinaryPi (FullData.A.row (146182 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 953941) := ⟨Elkies28.K28Z027.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146182 : Fin 149155) 953941
    Elkies28.K28Z027.datum692.translatedRoot Elkies28.K28Z027.datum693.translatedRoot Elkies28.K28Z027.datum694.translatedRoot
    Elkies28.K28Z027.datum692.exponent Elkies28.K28Z027.datum693.exponent Elkies28.K28Z027.datum694.exponent
    Elkies28.K28Z027.datum692.root Elkies28.K28Z027.datum693.root Elkies28.K28Z027.datum694.root
    75109 75110 75111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum692 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum692 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum692 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum693 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum693 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum693 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum694 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum694 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum694 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146182) =
      [(75109, 2), (75110, 2), (75111, 2)])

/-- Fully split scalar CSR row 146183, above 954001. -/
theorem row_146183 : ordinaryPi (FullData.A.row (146183 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954001) := ⟨Elkies28.K28Z027.datum697.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146183 : Fin 149155) 954001
    Elkies28.K28Z027.datum697.translatedRoot Elkies28.K28Z027.datum698.translatedRoot Elkies28.K28Z027.datum699.translatedRoot
    Elkies28.K28Z027.datum697.exponent Elkies28.K28Z027.datum698.exponent Elkies28.K28Z027.datum699.exponent
    Elkies28.K28Z027.datum697.root Elkies28.K28Z027.datum698.root Elkies28.K28Z027.datum699.root
    75114 75115 75116
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum697 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum697 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum697 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum698 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum698 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum698 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum699 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum699 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum699 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75116, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146183) =
      [(75114, 2), (75115, 2), (75116, 2)])

/-- Fully split scalar CSR row 146184, above 954043. -/
theorem row_146184 : ordinaryPi (FullData.A.row (146184 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954043) := ⟨Elkies28.K28Z027.datum702.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146184 : Fin 149155) 954043
    Elkies28.K28Z027.datum702.translatedRoot Elkies28.K28Z027.datum703.translatedRoot Elkies28.K28Z027.datum704.translatedRoot
    Elkies28.K28Z027.datum702.exponent Elkies28.K28Z027.datum703.exponent Elkies28.K28Z027.datum704.exponent
    Elkies28.K28Z027.datum702.root Elkies28.K28Z027.datum703.root Elkies28.K28Z027.datum704.root
    75119 75120 75121
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum702 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum702 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum702 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum703 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum703 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum703 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum704 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum704 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum704 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75121, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146184) =
      [(75119, 2), (75120, 2), (75121, 2)])

/-- Fully split scalar CSR row 146185, above 954157. -/
theorem row_146185 : ordinaryPi (FullData.A.row (146185 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954157) := ⟨Elkies28.K28Z027.datum709.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146185 : Fin 149155) 954157
    Elkies28.K28Z027.datum709.translatedRoot Elkies28.K28Z027.datum710.translatedRoot Elkies28.K28Z027.datum711.translatedRoot
    Elkies28.K28Z027.datum709.exponent Elkies28.K28Z027.datum710.exponent Elkies28.K28Z027.datum711.exponent
    Elkies28.K28Z027.datum709.root Elkies28.K28Z027.datum710.root Elkies28.K28Z027.datum711.root
    75126 75127 75128
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum709 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum709 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum709 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum710 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum710 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum710 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum711 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum711 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum711 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75128, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146185) =
      [(75126, 2), (75127, 2), (75128, 2)])

/-- Fully split scalar CSR row 146186, above 954203. -/
theorem row_146186 : ordinaryPi (FullData.A.row (146186 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954203) := ⟨Elkies28.K28Z027.datum713.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146186 : Fin 149155) 954203
    Elkies28.K28Z027.datum713.translatedRoot Elkies28.K28Z027.datum714.translatedRoot Elkies28.K28Z027.datum715.translatedRoot
    Elkies28.K28Z027.datum713.exponent Elkies28.K28Z027.datum714.exponent Elkies28.K28Z027.datum715.exponent
    Elkies28.K28Z027.datum713.root Elkies28.K28Z027.datum714.root Elkies28.K28Z027.datum715.root
    75130 75131 75132
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum713 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum713 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum713 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum714 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum714 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum714 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum715 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum715 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum715 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75132, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146186) =
      [(75130, 2), (75131, 2), (75132, 2)])

/-- Fully split scalar CSR row 146187, above 954221. -/
theorem row_146187 : ordinaryPi (FullData.A.row (146187 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954221) := ⟨Elkies28.K28Z027.datum716.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146187 : Fin 149155) 954221
    Elkies28.K28Z027.datum716.translatedRoot Elkies28.K28Z027.datum717.translatedRoot Elkies28.K28Z027.datum718.translatedRoot
    Elkies28.K28Z027.datum716.exponent Elkies28.K28Z027.datum717.exponent Elkies28.K28Z027.datum718.exponent
    Elkies28.K28Z027.datum716.root Elkies28.K28Z027.datum717.root Elkies28.K28Z027.datum718.root
    75133 75134 75135
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum716 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum716 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum716 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum717 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum717 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum717 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum718 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum718 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum718 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75135, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146187) =
      [(75133, 2), (75134, 2), (75135, 2)])

/-- Fully split scalar CSR row 146188, above 954277. -/
theorem row_146188 : ordinaryPi (FullData.A.row (146188 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954277) := ⟨Elkies28.K28Z027.datum721.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146188 : Fin 149155) 954277
    Elkies28.K28Z027.datum721.translatedRoot Elkies28.K28Z027.datum722.translatedRoot Elkies28.K28Z027.datum723.translatedRoot
    Elkies28.K28Z027.datum721.exponent Elkies28.K28Z027.datum722.exponent Elkies28.K28Z027.datum723.exponent
    Elkies28.K28Z027.datum721.root Elkies28.K28Z027.datum722.root Elkies28.K28Z027.datum723.root
    75138 75139 75140
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum721 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum721 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum721 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum722 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum722 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum722 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum723 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum723 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum723 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75140, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146188) =
      [(75138, 2), (75139, 2), (75140, 2)])

/-- Fully split scalar CSR row 146189, above 954307. -/
theorem row_146189 : ordinaryPi (FullData.A.row (146189 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954307) := ⟨Elkies28.K28Z027.datum725.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146189 : Fin 149155) 954307
    Elkies28.K28Z027.datum725.translatedRoot Elkies28.K28Z027.datum726.translatedRoot Elkies28.K28Z027.datum727.translatedRoot
    Elkies28.K28Z027.datum725.exponent Elkies28.K28Z027.datum726.exponent Elkies28.K28Z027.datum727.exponent
    Elkies28.K28Z027.datum725.root Elkies28.K28Z027.datum726.root Elkies28.K28Z027.datum727.root
    75142 75143 75144
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum725 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum725 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum725 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum726 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum726 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum726 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum727 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum727 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum727 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75144, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146189) =
      [(75142, 2), (75143, 2), (75144, 2)])

/-- Fully split scalar CSR row 146190, above 954491. -/
theorem row_146190 : ordinaryPi (FullData.A.row (146190 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954491) := ⟨Elkies28.K28Z027.datum735.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146190 : Fin 149155) 954491
    Elkies28.K28Z027.datum735.translatedRoot Elkies28.K28Z027.datum736.translatedRoot Elkies28.K28Z027.datum737.translatedRoot
    Elkies28.K28Z027.datum735.exponent Elkies28.K28Z027.datum736.exponent Elkies28.K28Z027.datum737.exponent
    Elkies28.K28Z027.datum735.root Elkies28.K28Z027.datum736.root Elkies28.K28Z027.datum737.root
    75152 75153 75154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum735 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum735 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum735 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum736 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum736 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum736 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum737 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum737 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum737 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146190) =
      [(75152, 2), (75153, 2), (75154, 2)])

/-- Fully split scalar CSR row 146191, above 954497. -/
theorem row_146191 : ordinaryPi (FullData.A.row (146191 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954497) := ⟨Elkies28.K28Z027.datum738.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146191 : Fin 149155) 954497
    Elkies28.K28Z027.datum738.translatedRoot Elkies28.K28Z027.datum739.translatedRoot Elkies28.K28Z027.datum740.translatedRoot
    Elkies28.K28Z027.datum738.exponent Elkies28.K28Z027.datum739.exponent Elkies28.K28Z027.datum740.exponent
    Elkies28.K28Z027.datum738.root Elkies28.K28Z027.datum739.root Elkies28.K28Z027.datum740.root
    75155 75156 75157
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum738 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum738 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum738 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum739 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum739 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum739 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum739 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum739 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum740 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum740 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum740 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75157, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146191) =
      [(75155, 2), (75156, 2), (75157, 2)])

/-- Fully split scalar CSR row 146192, above 954599. -/
theorem row_146192 : ordinaryPi (FullData.A.row (146192 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954599) := ⟨Elkies28.K28Z027.datum744.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146192 : Fin 149155) 954599
    Elkies28.K28Z027.datum744.translatedRoot Elkies28.K28Z027.datum745.translatedRoot Elkies28.K28Z027.datum746.translatedRoot
    Elkies28.K28Z027.datum744.exponent Elkies28.K28Z027.datum745.exponent Elkies28.K28Z027.datum746.exponent
    Elkies28.K28Z027.datum744.root Elkies28.K28Z027.datum745.root Elkies28.K28Z027.datum746.root
    75161 75162 75163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum744 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum744 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum744 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum745 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum745 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum745 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum746 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum746 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum746 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146192) =
      [(75161, 2), (75162, 2), (75163, 2)])

/-- Fully split scalar CSR row 146193, above 954671. -/
theorem row_146193 : ordinaryPi (FullData.A.row (146193 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954671) := ⟨Elkies28.K28Z027.datum750.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146193 : Fin 149155) 954671
    Elkies28.K28Z027.datum750.translatedRoot Elkies28.K28Z027.datum751.translatedRoot Elkies28.K28Z027.datum752.translatedRoot
    Elkies28.K28Z027.datum750.exponent Elkies28.K28Z027.datum751.exponent Elkies28.K28Z027.datum752.exponent
    Elkies28.K28Z027.datum750.root Elkies28.K28Z027.datum751.root Elkies28.K28Z027.datum752.root
    75167 75168 75169
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum750 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum750 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum750 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum751 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum751 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum751 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum752 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum752 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum752 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75169, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146193) =
      [(75167, 2), (75168, 2), (75169, 2)])

/-- Fully split scalar CSR row 146194, above 954827. -/
theorem row_146194 : ordinaryPi (FullData.A.row (146194 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954827) := ⟨Elkies28.K28Z027.datum759.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146194 : Fin 149155) 954827
    Elkies28.K28Z027.datum759.translatedRoot Elkies28.K28Z027.datum760.translatedRoot Elkies28.K28Z027.datum761.translatedRoot
    Elkies28.K28Z027.datum759.exponent Elkies28.K28Z027.datum760.exponent Elkies28.K28Z027.datum761.exponent
    Elkies28.K28Z027.datum759.root Elkies28.K28Z027.datum760.root Elkies28.K28Z027.datum761.root
    75176 75177 75178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum759 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum759 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum759 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum760 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum760 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum760 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum761 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum761 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum761 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146194) =
      [(75176, 2), (75177, 2), (75178, 2)])

/-- Fully split scalar CSR row 146195, above 954853. -/
theorem row_146195 : ordinaryPi (FullData.A.row (146195 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954853) := ⟨Elkies28.K28Z027.datum762.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146195 : Fin 149155) 954853
    Elkies28.K28Z027.datum762.translatedRoot Elkies28.K28Z027.datum763.translatedRoot Elkies28.K28Z027.datum764.translatedRoot
    Elkies28.K28Z027.datum762.exponent Elkies28.K28Z027.datum763.exponent Elkies28.K28Z027.datum764.exponent
    Elkies28.K28Z027.datum762.root Elkies28.K28Z027.datum763.root Elkies28.K28Z027.datum764.root
    75179 75180 75181
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum762 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum762 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum762 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum763 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum763 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum763 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum764 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum764 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum764 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75181, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146195) =
      [(75179, 2), (75180, 2), (75181, 2)])

/-- Fully split scalar CSR row 146196, above 954923. -/
theorem row_146196 : ordinaryPi (FullData.A.row (146196 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954923) := ⟨Elkies28.K28Z027.datum769.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146196 : Fin 149155) 954923
    Elkies28.K28Z027.datum769.translatedRoot Elkies28.K28Z027.datum770.translatedRoot Elkies28.K28Z027.datum771.translatedRoot
    Elkies28.K28Z027.datum769.exponent Elkies28.K28Z027.datum770.exponent Elkies28.K28Z027.datum771.exponent
    Elkies28.K28Z027.datum769.root Elkies28.K28Z027.datum770.root Elkies28.K28Z027.datum771.root
    75186 75187 75188
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum769 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum769 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum769 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum770 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum770 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum770 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum771 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum771 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum771 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75188, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146196) =
      [(75186, 2), (75187, 2), (75188, 2)])

/-- Fully split scalar CSR row 146197, above 954977. -/
theorem row_146197 : ordinaryPi (FullData.A.row (146197 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954977) := ⟨Elkies28.K28Z027.datum773.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146197 : Fin 149155) 954977
    Elkies28.K28Z027.datum773.translatedRoot Elkies28.K28Z027.datum774.translatedRoot Elkies28.K28Z027.datum775.translatedRoot
    Elkies28.K28Z027.datum773.exponent Elkies28.K28Z027.datum774.exponent Elkies28.K28Z027.datum775.exponent
    Elkies28.K28Z027.datum773.root Elkies28.K28Z027.datum774.root Elkies28.K28Z027.datum775.root
    75190 75191 75192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum773 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum773 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum773 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum774 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum774 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum774 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum775 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum775 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum775 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146197) =
      [(75190, 2), (75191, 2), (75192, 2)])

/-- Fully split scalar CSR row 146198, above 954979. -/
theorem row_146198 : ordinaryPi (FullData.A.row (146198 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 954979) := ⟨Elkies28.K28Z027.datum776.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146198 : Fin 149155) 954979
    Elkies28.K28Z027.datum776.translatedRoot Elkies28.K28Z027.datum777.translatedRoot Elkies28.K28Z027.datum778.translatedRoot
    Elkies28.K28Z027.datum776.exponent Elkies28.K28Z027.datum777.exponent Elkies28.K28Z027.datum778.exponent
    Elkies28.K28Z027.datum776.root Elkies28.K28Z027.datum777.root Elkies28.K28Z027.datum778.root
    75193 75194 75195
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum776 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum776 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum776 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum777 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum777 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum777 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum778 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum778 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum778 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75195, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146198) =
      [(75193, 2), (75194, 2), (75195, 2)])

/-- Fully split scalar CSR row 146199, above 955037. -/
theorem row_146199 : ordinaryPi (FullData.A.row (146199 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 955037) := ⟨Elkies28.K28Z027.datum779.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146199 : Fin 149155) 955037
    Elkies28.K28Z027.datum779.translatedRoot Elkies28.K28Z027.datum780.translatedRoot Elkies28.K28Z027.datum781.translatedRoot
    Elkies28.K28Z027.datum779.exponent Elkies28.K28Z027.datum780.exponent Elkies28.K28Z027.datum781.exponent
    Elkies28.K28Z027.datum779.root Elkies28.K28Z027.datum780.root Elkies28.K28Z027.datum781.root
    75196 75197 75198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum779 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum779 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum779 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum780 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum780 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum780 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum781 ∈ Elkies28.K28C375.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum781 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum781 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146199) =
      [(75196, 2), (75197, 2), (75198, 2)])

/-- Fully split scalar CSR row 146200, above 955139. -/
theorem row_146200 : ordinaryPi (FullData.A.row (146200 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 955139) := ⟨Elkies28.K28Z027.datum788.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146200 : Fin 149155) 955139
    Elkies28.K28Z027.datum788.translatedRoot Elkies28.K28Z027.datum789.translatedRoot Elkies28.K28Z027.datum790.translatedRoot
    Elkies28.K28Z027.datum788.exponent Elkies28.K28Z027.datum789.exponent Elkies28.K28Z027.datum790.exponent
    Elkies28.K28Z027.datum788.root Elkies28.K28Z027.datum789.root Elkies28.K28Z027.datum790.root
    75205 75206 75207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum788 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum788 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum788 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum789 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum789 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum789 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum790 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum790 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum790 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146200) =
      [(75205, 2), (75206, 2), (75207, 2)])

/-- Fully split scalar CSR row 146201, above 955267. -/
theorem row_146201 : ordinaryPi (FullData.A.row (146201 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 955267) := ⟨Elkies28.K28Z027.datum794.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146201 : Fin 149155) 955267
    Elkies28.K28Z027.datum794.translatedRoot Elkies28.K28Z027.datum795.translatedRoot Elkies28.K28Z027.datum796.translatedRoot
    Elkies28.K28Z027.datum794.exponent Elkies28.K28Z027.datum795.exponent Elkies28.K28Z027.datum796.exponent
    Elkies28.K28Z027.datum794.root Elkies28.K28Z027.datum795.root Elkies28.K28Z027.datum796.root
    75211 75212 75213
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum794 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum794 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum794 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum795 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum795 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum795 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum796 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum796 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum796 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75213, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146201) =
      [(75211, 2), (75212, 2), (75213, 2)])

/-- Fully split scalar CSR row 146202, above 955333. -/
theorem row_146202 : ordinaryPi (FullData.A.row (146202 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 955333) := ⟨Elkies28.K28Z027.datum799.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146202 : Fin 149155) 955333
    Elkies28.K28Z027.datum799.translatedRoot Elkies28.K28Z027.datum800.translatedRoot Elkies28.K28Z027.datum801.translatedRoot
    Elkies28.K28Z027.datum799.exponent Elkies28.K28Z027.datum800.exponent Elkies28.K28Z027.datum801.exponent
    Elkies28.K28Z027.datum799.root Elkies28.K28Z027.datum800.root Elkies28.K28Z027.datum801.root
    75216 75217 75218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum799 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum799 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum799 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum800 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum800 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum800 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum801 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum801 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum801 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146202) =
      [(75216, 2), (75217, 2), (75218, 2)])

/-- Fully split scalar CSR row 146203, above 955607. -/
theorem row_146203 : ordinaryPi (FullData.A.row (146203 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 955607) := ⟨Elkies28.K28Z027.datum812.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146203 : Fin 149155) 955607
    Elkies28.K28Z027.datum812.translatedRoot Elkies28.K28Z027.datum813.translatedRoot Elkies28.K28Z027.datum814.translatedRoot
    Elkies28.K28Z027.datum812.exponent Elkies28.K28Z027.datum813.exponent Elkies28.K28Z027.datum814.exponent
    Elkies28.K28Z027.datum812.root Elkies28.K28Z027.datum813.root Elkies28.K28Z027.datum814.root
    75229 75230 75231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum812 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum812 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum812 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum813 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum813 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum813 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum814 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum814 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum814 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146203) =
      [(75229, 2), (75230, 2), (75231, 2)])

/-- Fully split scalar CSR row 146204, above 955727. -/
theorem row_146204 : ordinaryPi (FullData.A.row (146204 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 955727) := ⟨Elkies28.K28Z027.datum818.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146204 : Fin 149155) 955727
    Elkies28.K28Z027.datum818.translatedRoot Elkies28.K28Z027.datum819.translatedRoot Elkies28.K28Z027.datum820.translatedRoot
    Elkies28.K28Z027.datum818.exponent Elkies28.K28Z027.datum819.exponent Elkies28.K28Z027.datum820.exponent
    Elkies28.K28Z027.datum818.root Elkies28.K28Z027.datum819.root Elkies28.K28Z027.datum820.root
    75235 75236 75237
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum818 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum818 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum818 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum818 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum818 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum819 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum819 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum819 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum820 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum820 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum820 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75237, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146204) =
      [(75235, 2), (75236, 2), (75237, 2)])

/-- Fully split scalar CSR row 146205, above 955777. -/
theorem row_146205 : ordinaryPi (FullData.A.row (146205 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 955777) := ⟨Elkies28.K28Z027.datum823.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146205 : Fin 149155) 955777
    Elkies28.K28Z027.datum823.translatedRoot Elkies28.K28Z027.datum824.translatedRoot Elkies28.K28Z027.datum825.translatedRoot
    Elkies28.K28Z027.datum823.exponent Elkies28.K28Z027.datum824.exponent Elkies28.K28Z027.datum825.exponent
    Elkies28.K28Z027.datum823.root Elkies28.K28Z027.datum824.root Elkies28.K28Z027.datum825.root
    75240 75241 75242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum823 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum823 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum823 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum824 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum824 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum824 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum825 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum825 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum825 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146205) =
      [(75240, 2), (75241, 2), (75242, 2)])

/-- Fully split scalar CSR row 146206, above 955807. -/
theorem row_146206 : ordinaryPi (FullData.A.row (146206 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 955807) := ⟨Elkies28.K28Z027.datum826.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146206 : Fin 149155) 955807
    Elkies28.K28Z027.datum826.translatedRoot Elkies28.K28Z027.datum827.translatedRoot Elkies28.K28Z027.datum828.translatedRoot
    Elkies28.K28Z027.datum826.exponent Elkies28.K28Z027.datum827.exponent Elkies28.K28Z027.datum828.exponent
    Elkies28.K28Z027.datum826.root Elkies28.K28Z027.datum827.root Elkies28.K28Z027.datum828.root
    75243 75244 75245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum826 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum826 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum826 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum827 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum827 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum827 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum828 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum828 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum828 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146206) =
      [(75243, 2), (75244, 2), (75245, 2)])

/-- Fully split scalar CSR row 146207, above 955841. -/
theorem row_146207 : ordinaryPi (FullData.A.row (146207 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 955841) := ⟨Elkies28.K28Z027.datum831.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146207 : Fin 149155) 955841
    Elkies28.K28Z027.datum831.translatedRoot Elkies28.K28Z027.datum832.translatedRoot Elkies28.K28Z027.datum833.translatedRoot
    Elkies28.K28Z027.datum831.exponent Elkies28.K28Z027.datum832.exponent Elkies28.K28Z027.datum833.exponent
    Elkies28.K28Z027.datum831.root Elkies28.K28Z027.datum832.root Elkies28.K28Z027.datum833.root
    75248 75249 75250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum831 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum831 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum831 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum832 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum832 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum832 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum833 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum833 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum833 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146207) =
      [(75248, 2), (75249, 2), (75250, 2)])

/-- Fully split scalar CSR row 146208, above 955901. -/
theorem row_146208 : ordinaryPi (FullData.A.row (146208 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 955901) := ⟨Elkies28.K28Z027.datum835.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146208 : Fin 149155) 955901
    Elkies28.K28Z027.datum835.translatedRoot Elkies28.K28Z027.datum836.translatedRoot Elkies28.K28Z027.datum837.translatedRoot
    Elkies28.K28Z027.datum835.exponent Elkies28.K28Z027.datum836.exponent Elkies28.K28Z027.datum837.exponent
    Elkies28.K28Z027.datum835.root Elkies28.K28Z027.datum836.root Elkies28.K28Z027.datum837.root
    75252 75253 75254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum835 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum835 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum835 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum836 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum836 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum836 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum837 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum837 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum837 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146208) =
      [(75252, 2), (75253, 2), (75254, 2)])

/-- Fully split scalar CSR row 146209, above 955919. -/
theorem row_146209 : ordinaryPi (FullData.A.row (146209 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 955919) := ⟨Elkies28.K28Z027.datum838.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146209 : Fin 149155) 955919
    Elkies28.K28Z027.datum838.translatedRoot Elkies28.K28Z027.datum839.translatedRoot Elkies28.K28Z027.datum840.translatedRoot
    Elkies28.K28Z027.datum838.exponent Elkies28.K28Z027.datum839.exponent Elkies28.K28Z027.datum840.exponent
    Elkies28.K28Z027.datum838.root Elkies28.K28Z027.datum839.root Elkies28.K28Z027.datum840.root
    75255 75256 75257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum838 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum838 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum838 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum839 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum839 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum839 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum840 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum840 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum840 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146209) =
      [(75255, 2), (75256, 2), (75257, 2)])

/-- Fully split scalar CSR row 146210, above 955987. -/
theorem row_146210 : ordinaryPi (FullData.A.row (146210 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 955987) := ⟨Elkies28.K28Z027.datum844.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146210 : Fin 149155) 955987
    Elkies28.K28Z027.datum844.translatedRoot Elkies28.K28Z027.datum845.translatedRoot Elkies28.K28Z027.datum846.translatedRoot
    Elkies28.K28Z027.datum844.exponent Elkies28.K28Z027.datum845.exponent Elkies28.K28Z027.datum846.exponent
    Elkies28.K28Z027.datum844.root Elkies28.K28Z027.datum845.root Elkies28.K28Z027.datum846.root
    75261 75262 75263
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum844 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum844 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum844 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum845 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum845 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum845 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum846 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum846 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum846 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75263, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146210) =
      [(75261, 2), (75262, 2), (75263, 2)])

/-- Fully split scalar CSR row 146211, above 956237. -/
theorem row_146211 : ordinaryPi (FullData.A.row (146211 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 956237) := ⟨Elkies28.K28Z027.datum855.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146211 : Fin 149155) 956237
    Elkies28.K28Z027.datum855.translatedRoot Elkies28.K28Z027.datum856.translatedRoot Elkies28.K28Z027.datum857.translatedRoot
    Elkies28.K28Z027.datum855.exponent Elkies28.K28Z027.datum856.exponent Elkies28.K28Z027.datum857.exponent
    Elkies28.K28Z027.datum855.root Elkies28.K28Z027.datum856.root Elkies28.K28Z027.datum857.root
    75272 75273 75274
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum855 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum855 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum855 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum856 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum856 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum856 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum857 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum857 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum857 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75274, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146211) =
      [(75272, 2), (75273, 2), (75274, 2)])

/-- Fully split scalar CSR row 146212, above 956311. -/
theorem row_146212 : ordinaryPi (FullData.A.row (146212 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 956311) := ⟨Elkies28.K28Z027.datum862.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146212 : Fin 149155) 956311
    Elkies28.K28Z027.datum862.translatedRoot Elkies28.K28Z027.datum863.translatedRoot Elkies28.K28Z027.datum864.translatedRoot
    Elkies28.K28Z027.datum862.exponent Elkies28.K28Z027.datum863.exponent Elkies28.K28Z027.datum864.exponent
    Elkies28.K28Z027.datum862.root Elkies28.K28Z027.datum863.root Elkies28.K28Z027.datum864.root
    75279 75280 75281
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum862 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum862 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum862 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum863 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum863 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum863 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum864 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum864 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum864 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75281, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146212) =
      [(75279, 2), (75280, 2), (75281, 2)])

/-- Fully split scalar CSR row 146213, above 956521. -/
theorem row_146213 : ordinaryPi (FullData.A.row (146213 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 956521) := ⟨Elkies28.K28Z027.datum876.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146213 : Fin 149155) 956521
    Elkies28.K28Z027.datum876.translatedRoot Elkies28.K28Z027.datum877.translatedRoot Elkies28.K28Z027.datum878.translatedRoot
    Elkies28.K28Z027.datum876.exponent Elkies28.K28Z027.datum877.exponent Elkies28.K28Z027.datum878.exponent
    Elkies28.K28Z027.datum876.root Elkies28.K28Z027.datum877.root Elkies28.K28Z027.datum878.root
    75293 75294 75295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum876 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum876 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum876 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum877 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum877 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum877 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum878 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum878 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum878 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146213) =
      [(75293, 2), (75294, 2), (75295, 2)])

/-- Fully split scalar CSR row 146214, above 956929. -/
theorem row_146214 : ordinaryPi (FullData.A.row (146214 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 956929) := ⟨Elkies28.K28Z027.datum894.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146214 : Fin 149155) 956929
    Elkies28.K28Z027.datum894.translatedRoot Elkies28.K28Z027.datum895.translatedRoot Elkies28.K28Z027.datum896.translatedRoot
    Elkies28.K28Z027.datum894.exponent Elkies28.K28Z027.datum895.exponent Elkies28.K28Z027.datum896.exponent
    Elkies28.K28Z027.datum894.root Elkies28.K28Z027.datum895.root Elkies28.K28Z027.datum896.root
    75311 75312 75313
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum894 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum894 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum894 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum895 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum895 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum895 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum896 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum896 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum896 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75313, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146214) =
      [(75311, 2), (75312, 2), (75313, 2)])

/-- Fully split scalar CSR row 146215, above 956951. -/
theorem row_146215 : ordinaryPi (FullData.A.row (146215 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 956951) := ⟨Elkies28.K28Z027.datum897.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146215 : Fin 149155) 956951
    Elkies28.K28Z027.datum897.translatedRoot Elkies28.K28Z027.datum898.translatedRoot Elkies28.K28Z027.datum899.translatedRoot
    Elkies28.K28Z027.datum897.exponent Elkies28.K28Z027.datum898.exponent Elkies28.K28Z027.datum899.exponent
    Elkies28.K28Z027.datum897.root Elkies28.K28Z027.datum898.root Elkies28.K28Z027.datum899.root
    75314 75315 75316
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum897 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum897 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum897 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum898 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum898 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum898 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum899 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum899 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum899 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75316, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146215) =
      [(75314, 2), (75315, 2), (75316, 2)])

/-- Fully split scalar CSR row 146216, above 957109. -/
theorem row_146216 : ordinaryPi (FullData.A.row (146216 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 957109) := ⟨Elkies28.K28Z027.datum909.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146216 : Fin 149155) 957109
    Elkies28.K28Z027.datum909.translatedRoot Elkies28.K28Z027.datum910.translatedRoot Elkies28.K28Z027.datum911.translatedRoot
    Elkies28.K28Z027.datum909.exponent Elkies28.K28Z027.datum910.exponent Elkies28.K28Z027.datum911.exponent
    Elkies28.K28Z027.datum909.root Elkies28.K28Z027.datum910.root Elkies28.K28Z027.datum911.root
    75326 75327 75328
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum909 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum909 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum909 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum910 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum910 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum910 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum911 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum911 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum911 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75328, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146216) =
      [(75326, 2), (75327, 2), (75328, 2)])

/-- Fully split scalar CSR row 146217, above 957161. -/
theorem row_146217 : ordinaryPi (FullData.A.row (146217 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 957161) := ⟨Elkies28.K28Z027.datum913.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146217 : Fin 149155) 957161
    Elkies28.K28Z027.datum913.translatedRoot Elkies28.K28Z027.datum914.translatedRoot Elkies28.K28Z027.datum915.translatedRoot
    Elkies28.K28Z027.datum913.exponent Elkies28.K28Z027.datum914.exponent Elkies28.K28Z027.datum915.exponent
    Elkies28.K28Z027.datum913.root Elkies28.K28Z027.datum914.root Elkies28.K28Z027.datum915.root
    75330 75331 75332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum913 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum913 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum913 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum914 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum914 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum914 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum915 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum915 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum915 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146217) =
      [(75330, 2), (75331, 2), (75332, 2)])

/-- Fully split scalar CSR row 146218, above 957181. -/
theorem row_146218 : ordinaryPi (FullData.A.row (146218 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 957181) := ⟨Elkies28.K28Z027.datum917.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146218 : Fin 149155) 957181
    Elkies28.K28Z027.datum917.translatedRoot Elkies28.K28Z027.datum918.translatedRoot Elkies28.K28Z027.datum919.translatedRoot
    Elkies28.K28Z027.datum917.exponent Elkies28.K28Z027.datum918.exponent Elkies28.K28Z027.datum919.exponent
    Elkies28.K28Z027.datum917.root Elkies28.K28Z027.datum918.root Elkies28.K28Z027.datum919.root
    75334 75335 75336
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum917 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum917 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum917 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum918 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum918 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum918 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum919 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum919 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum919 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75336, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146218) =
      [(75334, 2), (75335, 2), (75336, 2)])

/-- Fully split scalar CSR row 146219, above 957221. -/
theorem row_146219 : ordinaryPi (FullData.A.row (146219 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 957221) := ⟨Elkies28.K28Z027.datum921.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146219 : Fin 149155) 957221
    Elkies28.K28Z027.datum921.translatedRoot Elkies28.K28Z027.datum922.translatedRoot Elkies28.K28Z027.datum923.translatedRoot
    Elkies28.K28Z027.datum921.exponent Elkies28.K28Z027.datum922.exponent Elkies28.K28Z027.datum923.exponent
    Elkies28.K28Z027.datum921.root Elkies28.K28Z027.datum922.root Elkies28.K28Z027.datum923.root
    75338 75339 75340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum921 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum921 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum921 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum922 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum922 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum922 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum923 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum923 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum923 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146219) =
      [(75338, 2), (75339, 2), (75340, 2)])

/-- Fully split scalar CSR row 146220, above 957247. -/
theorem row_146220 : ordinaryPi (FullData.A.row (146220 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 957247) := ⟨Elkies28.K28Z027.datum925.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146220 : Fin 149155) 957247
    Elkies28.K28Z027.datum925.translatedRoot Elkies28.K28Z027.datum926.translatedRoot Elkies28.K28Z027.datum927.translatedRoot
    Elkies28.K28Z027.datum925.exponent Elkies28.K28Z027.datum926.exponent Elkies28.K28Z027.datum927.exponent
    Elkies28.K28Z027.datum925.root Elkies28.K28Z027.datum926.root Elkies28.K28Z027.datum927.root
    75342 75343 75344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum925 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum925 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum925 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum926 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum926 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum926 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum927 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum927 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum927 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146220) =
      [(75342, 2), (75343, 2), (75344, 2)])

/-- Fully split scalar CSR row 146221, above 957263. -/
theorem row_146221 : ordinaryPi (FullData.A.row (146221 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 957263) := ⟨Elkies28.K28Z027.datum928.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146221 : Fin 149155) 957263
    Elkies28.K28Z027.datum928.translatedRoot Elkies28.K28Z027.datum929.translatedRoot Elkies28.K28Z027.datum930.translatedRoot
    Elkies28.K28Z027.datum928.exponent Elkies28.K28Z027.datum929.exponent Elkies28.K28Z027.datum930.exponent
    Elkies28.K28Z027.datum928.root Elkies28.K28Z027.datum929.root Elkies28.K28Z027.datum930.root
    75345 75346 75347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum928 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum928 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum928 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum929 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum929 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum929 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum930 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum930 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum930 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146221) =
      [(75345, 2), (75346, 2), (75347, 2)])

/-- Fully split scalar CSR row 146222, above 957409. -/
theorem row_146222 : ordinaryPi (FullData.A.row (146222 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 957409) := ⟨Elkies28.K28Z027.datum936.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146222 : Fin 149155) 957409
    Elkies28.K28Z027.datum936.translatedRoot Elkies28.K28Z027.datum937.translatedRoot Elkies28.K28Z027.datum938.translatedRoot
    Elkies28.K28Z027.datum936.exponent Elkies28.K28Z027.datum937.exponent Elkies28.K28Z027.datum938.exponent
    Elkies28.K28Z027.datum936.root Elkies28.K28Z027.datum937.root Elkies28.K28Z027.datum938.root
    75353 75354 75355
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum936 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum936 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum936 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum937 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum937 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum937 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum938 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum938 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum938 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75355, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146222) =
      [(75353, 2), (75354, 2), (75355, 2)])

/-- Fully split scalar CSR row 146223, above 957413. -/
theorem row_146223 : ordinaryPi (FullData.A.row (146223 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 957413) := ⟨Elkies28.K28Z027.datum939.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146223 : Fin 149155) 957413
    Elkies28.K28Z027.datum939.translatedRoot Elkies28.K28Z027.datum940.translatedRoot Elkies28.K28Z027.datum941.translatedRoot
    Elkies28.K28Z027.datum939.exponent Elkies28.K28Z027.datum940.exponent Elkies28.K28Z027.datum941.exponent
    Elkies28.K28Z027.datum939.root Elkies28.K28Z027.datum940.root Elkies28.K28Z027.datum941.root
    75356 75357 75358
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum939 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum939 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum939 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum940 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum940 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum940 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum941 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum941 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum941 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75358, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146223) =
      [(75356, 2), (75357, 2), (75358, 2)])

/-- Fully split scalar CSR row 146224, above 957419. -/
theorem row_146224 : ordinaryPi (FullData.A.row (146224 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 957419) := ⟨Elkies28.K28Z027.datum942.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146224 : Fin 149155) 957419
    Elkies28.K28Z027.datum942.translatedRoot Elkies28.K28Z027.datum943.translatedRoot Elkies28.K28Z027.datum944.translatedRoot
    Elkies28.K28Z027.datum942.exponent Elkies28.K28Z027.datum943.exponent Elkies28.K28Z027.datum944.exponent
    Elkies28.K28Z027.datum942.root Elkies28.K28Z027.datum943.root Elkies28.K28Z027.datum944.root
    75359 75360 75361
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum942 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum942 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum942 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum943 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum943 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum943 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum944 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum944 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum944 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75361, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146224) =
      [(75359, 2), (75360, 2), (75361, 2)])

/-- Fully split scalar CSR row 146225, above 957431. -/
theorem row_146225 : ordinaryPi (FullData.A.row (146225 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 957431) := ⟨Elkies28.K28Z027.datum945.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146225 : Fin 149155) 957431
    Elkies28.K28Z027.datum945.translatedRoot Elkies28.K28Z027.datum946.translatedRoot Elkies28.K28Z027.datum947.translatedRoot
    Elkies28.K28Z027.datum945.exponent Elkies28.K28Z027.datum946.exponent Elkies28.K28Z027.datum947.exponent
    Elkies28.K28Z027.datum945.root Elkies28.K28Z027.datum946.root Elkies28.K28Z027.datum947.root
    75362 75363 75364
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum945 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum945 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum945 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum946 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum946 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum946 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum947 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum947 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum947 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75364, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146225) =
      [(75362, 2), (75363, 2), (75364, 2)])

/-- Fully split scalar CSR row 146226, above 957553. -/
theorem row_146226 : ordinaryPi (FullData.A.row (146226 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 957553) := ⟨Elkies28.K28Z027.datum950.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146226 : Fin 149155) 957553
    Elkies28.K28Z027.datum950.translatedRoot Elkies28.K28Z027.datum951.translatedRoot Elkies28.K28Z027.datum952.translatedRoot
    Elkies28.K28Z027.datum950.exponent Elkies28.K28Z027.datum951.exponent Elkies28.K28Z027.datum952.exponent
    Elkies28.K28Z027.datum950.root Elkies28.K28Z027.datum951.root Elkies28.K28Z027.datum952.root
    75367 75368 75369
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum950 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum950 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum950 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum950 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum950 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum951 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum951 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum951 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum952 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum952 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum952 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75369, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146226) =
      [(75367, 2), (75368, 2), (75369, 2)])

/-- Fully split scalar CSR row 146227, above 957563. -/
theorem row_146227 : ordinaryPi (FullData.A.row (146227 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 957563) := ⟨Elkies28.K28Z027.datum953.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146227 : Fin 149155) 957563
    Elkies28.K28Z027.datum953.translatedRoot Elkies28.K28Z027.datum954.translatedRoot Elkies28.K28Z027.datum955.translatedRoot
    Elkies28.K28Z027.datum953.exponent Elkies28.K28Z027.datum954.exponent Elkies28.K28Z027.datum955.exponent
    Elkies28.K28Z027.datum953.root Elkies28.K28Z027.datum954.root Elkies28.K28Z027.datum955.root
    75370 75371 75372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum953 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum953 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum953 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum954 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum954 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum954 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum955 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum955 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum955 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146227) =
      [(75370, 2), (75371, 2), (75372, 2)])

/-- Fully split scalar CSR row 146228, above 957703. -/
theorem row_146228 : ordinaryPi (FullData.A.row (146228 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 957703) := ⟨Elkies28.K28Z027.datum961.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146228 : Fin 149155) 957703
    Elkies28.K28Z027.datum961.translatedRoot Elkies28.K28Z027.datum962.translatedRoot Elkies28.K28Z027.datum963.translatedRoot
    Elkies28.K28Z027.datum961.exponent Elkies28.K28Z027.datum962.exponent Elkies28.K28Z027.datum963.exponent
    Elkies28.K28Z027.datum961.root Elkies28.K28Z027.datum962.root Elkies28.K28Z027.datum963.root
    75378 75379 75380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum961 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum961 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum961 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum962 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum962 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum962 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum963 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum963 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum963 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146228) =
      [(75378, 2), (75379, 2), (75380, 2)])

/-- Fully split scalar CSR row 146229, above 958141. -/
theorem row_146229 : ordinaryPi (FullData.A.row (146229 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 958141) := ⟨Elkies28.K28Z027.datum975.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146229 : Fin 149155) 958141
    Elkies28.K28Z027.datum975.translatedRoot Elkies28.K28Z027.datum976.translatedRoot Elkies28.K28Z027.datum977.translatedRoot
    Elkies28.K28Z027.datum975.exponent Elkies28.K28Z027.datum976.exponent Elkies28.K28Z027.datum977.exponent
    Elkies28.K28Z027.datum975.root Elkies28.K28Z027.datum976.root Elkies28.K28Z027.datum977.root
    75392 75393 75394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum975 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum975 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum975 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum976 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum976 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum976 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum977 ∈ Elkies28.K28C376.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum977 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum977 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146229) =
      [(75392, 2), (75393, 2), (75394, 2)])

/-- Fully split scalar CSR row 146230, above 958343. -/
theorem row_146230 : ordinaryPi (FullData.A.row (146230 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 958343) := ⟨Elkies28.K28Z027.datum986.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146230 : Fin 149155) 958343
    Elkies28.K28Z027.datum986.translatedRoot Elkies28.K28Z027.datum987.translatedRoot Elkies28.K28Z027.datum988.translatedRoot
    Elkies28.K28Z027.datum986.exponent Elkies28.K28Z027.datum987.exponent Elkies28.K28Z027.datum988.exponent
    Elkies28.K28Z027.datum986.root Elkies28.K28Z027.datum987.root Elkies28.K28Z027.datum988.root
    75403 75404 75405
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum986 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum986 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum986 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum987 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum987 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum987 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum988 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum988 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum988 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75405, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146230) =
      [(75403, 2), (75404, 2), (75405, 2)])

/-- Fully split scalar CSR row 146231, above 958367. -/
theorem row_146231 : ordinaryPi (FullData.A.row (146231 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 958367) := ⟨Elkies28.K28Z027.datum992.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146231 : Fin 149155) 958367
    Elkies28.K28Z027.datum992.translatedRoot Elkies28.K28Z027.datum993.translatedRoot Elkies28.K28Z027.datum994.translatedRoot
    Elkies28.K28Z027.datum992.exponent Elkies28.K28Z027.datum993.exponent Elkies28.K28Z027.datum994.exponent
    Elkies28.K28Z027.datum992.root Elkies28.K28Z027.datum993.root Elkies28.K28Z027.datum994.root
    75409 75410 75411
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum992 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum992 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum992 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum993 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum993 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum993 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum994 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum994 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum994 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75411, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146231) =
      [(75409, 2), (75410, 2), (75411, 2)])

/-- Fully split scalar CSR row 146232, above 958423. -/
theorem row_146232 : ordinaryPi (FullData.A.row (146232 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 958423) := ⟨Elkies28.K28Z027.datum997.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146232 : Fin 149155) 958423
    Elkies28.K28Z027.datum997.translatedRoot Elkies28.K28Z027.datum998.translatedRoot Elkies28.K28Z027.datum999.translatedRoot
    Elkies28.K28Z027.datum997.exponent Elkies28.K28Z027.datum998.exponent Elkies28.K28Z027.datum999.exponent
    Elkies28.K28Z027.datum997.root Elkies28.K28Z027.datum998.root Elkies28.K28Z027.datum999.root
    75414 75415 75416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum997 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum997 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum997 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum998 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum998 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum998 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum999 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum999 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum999 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146232) =
      [(75414, 2), (75415, 2), (75416, 2)])

/-- Fully split scalar CSR row 146233, above 958439. -/
theorem row_146233 : ordinaryPi (FullData.A.row (146233 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 958439) := ⟨Elkies28.K28Z028.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146233 : Fin 149155) 958439
    Elkies28.K28Z028.datum000.translatedRoot Elkies28.K28Z028.datum001.translatedRoot Elkies28.K28Z028.datum002.translatedRoot
    Elkies28.K28Z028.datum000.exponent Elkies28.K28Z028.datum001.exponent Elkies28.K28Z028.datum002.exponent
    Elkies28.K28Z028.datum000.root Elkies28.K28Z028.datum001.root Elkies28.K28Z028.datum002.root
    75417 75418 75419
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum000 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum000 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum000 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum001 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum001 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum001 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum002 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum002 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum002 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75419, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146233) =
      [(75417, 2), (75418, 2), (75419, 2)])

/-- Fully split scalar CSR row 146234, above 958553. -/
theorem row_146234 : ordinaryPi (FullData.A.row (146234 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 958553) := ⟨Elkies28.K28Z028.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146234 : Fin 149155) 958553
    Elkies28.K28Z028.datum009.translatedRoot Elkies28.K28Z028.datum010.translatedRoot Elkies28.K28Z028.datum011.translatedRoot
    Elkies28.K28Z028.datum009.exponent Elkies28.K28Z028.datum010.exponent Elkies28.K28Z028.datum011.exponent
    Elkies28.K28Z028.datum009.root Elkies28.K28Z028.datum010.root Elkies28.K28Z028.datum011.root
    75426 75427 75428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum009 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum009 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum009 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum010 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum010 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum010 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum011 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum011 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum011 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146234) =
      [(75426, 2), (75427, 2), (75428, 2)])

/-- Fully split scalar CSR row 146235, above 958637. -/
theorem row_146235 : ordinaryPi (FullData.A.row (146235 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 958637) := ⟨Elkies28.K28Z028.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146235 : Fin 149155) 958637
    Elkies28.K28Z028.datum015.translatedRoot Elkies28.K28Z028.datum016.translatedRoot Elkies28.K28Z028.datum017.translatedRoot
    Elkies28.K28Z028.datum015.exponent Elkies28.K28Z028.datum016.exponent Elkies28.K28Z028.datum017.exponent
    Elkies28.K28Z028.datum015.root Elkies28.K28Z028.datum016.root Elkies28.K28Z028.datum017.root
    75432 75433 75434
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum015 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum015 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum015 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum016 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum016 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum016 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum017 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum017 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum017 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75434, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146235) =
      [(75432, 2), (75433, 2), (75434, 2)])

/-- Fully split scalar CSR row 146236, above 958739. -/
theorem row_146236 : ordinaryPi (FullData.A.row (146236 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 958739) := ⟨Elkies28.K28Z028.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146236 : Fin 149155) 958739
    Elkies28.K28Z028.datum022.translatedRoot Elkies28.K28Z028.datum023.translatedRoot Elkies28.K28Z028.datum024.translatedRoot
    Elkies28.K28Z028.datum022.exponent Elkies28.K28Z028.datum023.exponent Elkies28.K28Z028.datum024.exponent
    Elkies28.K28Z028.datum022.root Elkies28.K28Z028.datum023.root Elkies28.K28Z028.datum024.root
    75439 75440 75441
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum022 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum022 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum022 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum023 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum023 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum023 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum024 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum024 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum024 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75441, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146236) =
      [(75439, 2), (75440, 2), (75441, 2)])

/-- Fully split scalar CSR row 146237, above 958777. -/
theorem row_146237 : ordinaryPi (FullData.A.row (146237 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 958777) := ⟨Elkies28.K28Z028.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146237 : Fin 149155) 958777
    Elkies28.K28Z028.datum025.translatedRoot Elkies28.K28Z028.datum026.translatedRoot Elkies28.K28Z028.datum027.translatedRoot
    Elkies28.K28Z028.datum025.exponent Elkies28.K28Z028.datum026.exponent Elkies28.K28Z028.datum027.exponent
    Elkies28.K28Z028.datum025.root Elkies28.K28Z028.datum026.root Elkies28.K28Z028.datum027.root
    75442 75443 75444
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum025 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum025 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum025 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum026 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum026 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum026 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum027 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum027 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum027 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75444, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146237) =
      [(75442, 2), (75443, 2), (75444, 2)])

/-- Fully split scalar CSR row 146238, above 958871. -/
theorem row_146238 : ordinaryPi (FullData.A.row (146238 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 958871) := ⟨Elkies28.K28Z028.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146238 : Fin 149155) 958871
    Elkies28.K28Z028.datum033.translatedRoot Elkies28.K28Z028.datum034.translatedRoot Elkies28.K28Z028.datum035.translatedRoot
    Elkies28.K28Z028.datum033.exponent Elkies28.K28Z028.datum034.exponent Elkies28.K28Z028.datum035.exponent
    Elkies28.K28Z028.datum033.root Elkies28.K28Z028.datum034.root Elkies28.K28Z028.datum035.root
    75450 75451 75452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum033 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum033 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum033 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum034 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum034 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum034 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum035 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum035 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum035 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146238) =
      [(75450, 2), (75451, 2), (75452, 2)])

/-- Fully split scalar CSR row 146239, above 958973. -/
theorem row_146239 : ordinaryPi (FullData.A.row (146239 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 958973) := ⟨Elkies28.K28Z028.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146239 : Fin 149155) 958973
    Elkies28.K28Z028.datum042.translatedRoot Elkies28.K28Z028.datum043.translatedRoot Elkies28.K28Z028.datum044.translatedRoot
    Elkies28.K28Z028.datum042.exponent Elkies28.K28Z028.datum043.exponent Elkies28.K28Z028.datum044.exponent
    Elkies28.K28Z028.datum042.root Elkies28.K28Z028.datum043.root Elkies28.K28Z028.datum044.root
    75459 75460 75461
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum042 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum042 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum042 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum043 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum043 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum043 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum044 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum044 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum044 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75461, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146239) =
      [(75459, 2), (75460, 2), (75461, 2)])

/-- Fully split scalar CSR row 146240, above 959093. -/
theorem row_146240 : ordinaryPi (FullData.A.row (146240 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 959093) := ⟨Elkies28.K28Z028.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146240 : Fin 149155) 959093
    Elkies28.K28Z028.datum047.translatedRoot Elkies28.K28Z028.datum048.translatedRoot Elkies28.K28Z028.datum049.translatedRoot
    Elkies28.K28Z028.datum047.exponent Elkies28.K28Z028.datum048.exponent Elkies28.K28Z028.datum049.exponent
    Elkies28.K28Z028.datum047.root Elkies28.K28Z028.datum048.root Elkies28.K28Z028.datum049.root
    75464 75465 75466
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum047 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum047 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum047 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum048 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum048 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum048 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum049 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum049 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum049 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75466, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146240) =
      [(75464, 2), (75465, 2), (75466, 2)])

/-- Fully split scalar CSR row 146241, above 959099. -/
theorem row_146241 : ordinaryPi (FullData.A.row (146241 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 959099) := ⟨Elkies28.K28Z028.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146241 : Fin 149155) 959099
    Elkies28.K28Z028.datum050.translatedRoot Elkies28.K28Z028.datum051.translatedRoot Elkies28.K28Z028.datum052.translatedRoot
    Elkies28.K28Z028.datum050.exponent Elkies28.K28Z028.datum051.exponent Elkies28.K28Z028.datum052.exponent
    Elkies28.K28Z028.datum050.root Elkies28.K28Z028.datum051.root Elkies28.K28Z028.datum052.root
    75467 75468 75469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum050 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum050 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum050 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum051 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum051 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum051 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum052 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum052 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum052 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146241) =
      [(75467, 2), (75468, 2), (75469, 2)])

/-- Fully split scalar CSR row 146242, above 959267. -/
theorem row_146242 : ordinaryPi (FullData.A.row (146242 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 959267) := ⟨Elkies28.K28Z028.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146242 : Fin 149155) 959267
    Elkies28.K28Z028.datum061.translatedRoot Elkies28.K28Z028.datum062.translatedRoot Elkies28.K28Z028.datum063.translatedRoot
    Elkies28.K28Z028.datum061.exponent Elkies28.K28Z028.datum062.exponent Elkies28.K28Z028.datum063.exponent
    Elkies28.K28Z028.datum061.root Elkies28.K28Z028.datum062.root Elkies28.K28Z028.datum063.root
    75478 75479 75480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum061 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum061 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum061 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum062 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum062 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum062 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum063 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum063 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum063 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146242) =
      [(75478, 2), (75479, 2), (75480, 2)])

/-- Fully split scalar CSR row 146243, above 959323. -/
theorem row_146243 : ordinaryPi (FullData.A.row (146243 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 959323) := ⟨Elkies28.K28Z028.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146243 : Fin 149155) 959323
    Elkies28.K28Z028.datum064.translatedRoot Elkies28.K28Z028.datum065.translatedRoot Elkies28.K28Z028.datum066.translatedRoot
    Elkies28.K28Z028.datum064.exponent Elkies28.K28Z028.datum065.exponent Elkies28.K28Z028.datum066.exponent
    Elkies28.K28Z028.datum064.root Elkies28.K28Z028.datum065.root Elkies28.K28Z028.datum066.root
    75481 75482 75483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum064 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum064 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum064 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum065 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum065 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum065 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum066 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum066 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum066 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146243) =
      [(75481, 2), (75482, 2), (75483, 2)])

/-- Fully split scalar CSR row 146244, above 959383. -/
theorem row_146244 : ordinaryPi (FullData.A.row (146244 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 959383) := ⟨Elkies28.K28Z028.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146244 : Fin 149155) 959383
    Elkies28.K28Z028.datum071.translatedRoot Elkies28.K28Z028.datum072.translatedRoot Elkies28.K28Z028.datum073.translatedRoot
    Elkies28.K28Z028.datum071.exponent Elkies28.K28Z028.datum072.exponent Elkies28.K28Z028.datum073.exponent
    Elkies28.K28Z028.datum071.root Elkies28.K28Z028.datum072.root Elkies28.K28Z028.datum073.root
    75488 75489 75490
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum071 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum071 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum071 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum072 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum072 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum072 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum073 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum073 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum073 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75490, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146244) =
      [(75488, 2), (75489, 2), (75490, 2)])

/-- Fully split scalar CSR row 146245, above 959471. -/
theorem row_146245 : ordinaryPi (FullData.A.row (146245 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 959471) := ⟨Elkies28.K28Z028.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146245 : Fin 149155) 959471
    Elkies28.K28Z028.datum078.translatedRoot Elkies28.K28Z028.datum079.translatedRoot Elkies28.K28Z028.datum080.translatedRoot
    Elkies28.K28Z028.datum078.exponent Elkies28.K28Z028.datum079.exponent Elkies28.K28Z028.datum080.exponent
    Elkies28.K28Z028.datum078.root Elkies28.K28Z028.datum079.root Elkies28.K28Z028.datum080.root
    75495 75496 75497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum078 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum078 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum078 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum079 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum079 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum079 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum080 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum080 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum080 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146245) =
      [(75495, 2), (75496, 2), (75497, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
