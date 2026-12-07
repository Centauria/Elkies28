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
/-- Fully split scalar CSR row 145246, above 879239. -/
theorem row_145246 : ordinaryPi (FullData.A.row (145246 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879239) := ⟨Elkies28.K28Z022.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145246 : Fin 149155) 879239
    Elkies28.K28Z022.datum185.translatedRoot Elkies28.K28Z022.datum186.translatedRoot Elkies28.K28Z022.datum187.translatedRoot
    Elkies28.K28Z022.datum185.exponent Elkies28.K28Z022.datum186.exponent Elkies28.K28Z022.datum187.exponent
    Elkies28.K28Z022.datum185.root Elkies28.K28Z022.datum186.root Elkies28.K28Z022.datum187.root
    69602 69603 69604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum185 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum185 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum185 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum186 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum186 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum186 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum187 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum187 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum187 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145246) =
      [(69602, 2), (69603, 2), (69604, 2)])

/-- Fully split scalar CSR row 145247, above 879247. -/
theorem row_145247 : ordinaryPi (FullData.A.row (145247 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879247) := ⟨Elkies28.K28Z022.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145247 : Fin 149155) 879247
    Elkies28.K28Z022.datum188.translatedRoot Elkies28.K28Z022.datum189.translatedRoot Elkies28.K28Z022.datum190.translatedRoot
    Elkies28.K28Z022.datum188.exponent Elkies28.K28Z022.datum189.exponent Elkies28.K28Z022.datum190.exponent
    Elkies28.K28Z022.datum188.root Elkies28.K28Z022.datum189.root Elkies28.K28Z022.datum190.root
    69605 69606 69607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum188 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum188 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum188 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum189 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum189 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum189 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum190 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum190 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum190 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145247) =
      [(69605, 2), (69606, 2), (69607, 2)])

/-- Fully split scalar CSR row 145248, above 879331. -/
theorem row_145248 : ordinaryPi (FullData.A.row (145248 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879331) := ⟨Elkies28.K28Z022.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145248 : Fin 149155) 879331
    Elkies28.K28Z022.datum193.translatedRoot Elkies28.K28Z022.datum194.translatedRoot Elkies28.K28Z022.datum195.translatedRoot
    Elkies28.K28Z022.datum193.exponent Elkies28.K28Z022.datum194.exponent Elkies28.K28Z022.datum195.exponent
    Elkies28.K28Z022.datum193.root Elkies28.K28Z022.datum194.root Elkies28.K28Z022.datum195.root
    69610 69611 69612
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum193 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum193 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum193 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum194 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum194 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum194 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum195 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum195 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum195 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69612, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145248) =
      [(69610, 2), (69611, 2), (69612, 2)])

/-- Fully split scalar CSR row 145249, above 879523. -/
theorem row_145249 : ordinaryPi (FullData.A.row (145249 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879523) := ⟨Elkies28.K28Z022.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145249 : Fin 149155) 879523
    Elkies28.K28Z022.datum199.translatedRoot Elkies28.K28Z022.datum200.translatedRoot Elkies28.K28Z022.datum201.translatedRoot
    Elkies28.K28Z022.datum199.exponent Elkies28.K28Z022.datum200.exponent Elkies28.K28Z022.datum201.exponent
    Elkies28.K28Z022.datum199.root Elkies28.K28Z022.datum200.root Elkies28.K28Z022.datum201.root
    69616 69617 69618
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum199 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum199 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum199 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum200 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum200 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum200 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum201 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum201 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum201 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69618, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145249) =
      [(69616, 2), (69617, 2), (69618, 2)])

/-- Fully split scalar CSR row 145250, above 879581. -/
theorem row_145250 : ordinaryPi (FullData.A.row (145250 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879581) := ⟨Elkies28.K28Z022.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145250 : Fin 149155) 879581
    Elkies28.K28Z022.datum204.translatedRoot Elkies28.K28Z022.datum205.translatedRoot Elkies28.K28Z022.datum206.translatedRoot
    Elkies28.K28Z022.datum204.exponent Elkies28.K28Z022.datum205.exponent Elkies28.K28Z022.datum206.exponent
    Elkies28.K28Z022.datum204.root Elkies28.K28Z022.datum205.root Elkies28.K28Z022.datum206.root
    69621 69622 69623
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum204 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum204 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum204 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum205 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum205 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum205 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum206 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum206 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum206 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69623, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145250) =
      [(69621, 2), (69622, 2), (69623, 2)])

/-- Fully split scalar CSR row 145251, above 879623. -/
theorem row_145251 : ordinaryPi (FullData.A.row (145251 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879623) := ⟨Elkies28.K28Z022.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145251 : Fin 149155) 879623
    Elkies28.K28Z022.datum208.translatedRoot Elkies28.K28Z022.datum209.translatedRoot Elkies28.K28Z022.datum210.translatedRoot
    Elkies28.K28Z022.datum208.exponent Elkies28.K28Z022.datum209.exponent Elkies28.K28Z022.datum210.exponent
    Elkies28.K28Z022.datum208.root Elkies28.K28Z022.datum209.root Elkies28.K28Z022.datum210.root
    69625 69626 69627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum208 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum208 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum208 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum209 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum209 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum209 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum210 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum210 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum210 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145251) =
      [(69625, 2), (69626, 2), (69627, 2)])

/-- Fully split scalar CSR row 145252, above 879667. -/
theorem row_145252 : ordinaryPi (FullData.A.row (145252 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879667) := ⟨Elkies28.K28Z022.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145252 : Fin 149155) 879667
    Elkies28.K28Z022.datum212.translatedRoot Elkies28.K28Z022.datum213.translatedRoot Elkies28.K28Z022.datum214.translatedRoot
    Elkies28.K28Z022.datum212.exponent Elkies28.K28Z022.datum213.exponent Elkies28.K28Z022.datum214.exponent
    Elkies28.K28Z022.datum212.root Elkies28.K28Z022.datum213.root Elkies28.K28Z022.datum214.root
    69629 69630 69631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum212 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum212 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum212 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum213 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum213 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum213 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum214 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum214 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum214 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145252) =
      [(69629, 2), (69630, 2), (69631, 2)])

/-- Fully split scalar CSR row 145253, above 879679. -/
theorem row_145253 : ordinaryPi (FullData.A.row (145253 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879679) := ⟨Elkies28.K28Z022.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145253 : Fin 149155) 879679
    Elkies28.K28Z022.datum216.translatedRoot Elkies28.K28Z022.datum217.translatedRoot Elkies28.K28Z022.datum218.translatedRoot
    Elkies28.K28Z022.datum216.exponent Elkies28.K28Z022.datum217.exponent Elkies28.K28Z022.datum218.exponent
    Elkies28.K28Z022.datum216.root Elkies28.K28Z022.datum217.root Elkies28.K28Z022.datum218.root
    69633 69634 69635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum216 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum216 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum216 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum217 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum217 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum217 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum218 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum218 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum218 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145253) =
      [(69633, 2), (69634, 2), (69635, 2)])

/-- Fully split scalar CSR row 145254, above 879799. -/
theorem row_145254 : ordinaryPi (FullData.A.row (145254 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879799) := ⟨Elkies28.K28Z022.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145254 : Fin 149155) 879799
    Elkies28.K28Z022.datum224.translatedRoot Elkies28.K28Z022.datum225.translatedRoot Elkies28.K28Z022.datum226.translatedRoot
    Elkies28.K28Z022.datum224.exponent Elkies28.K28Z022.datum225.exponent Elkies28.K28Z022.datum226.exponent
    Elkies28.K28Z022.datum224.root Elkies28.K28Z022.datum225.root Elkies28.K28Z022.datum226.root
    69641 69642 69643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum224 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum224 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum224 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum225 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum225 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum225 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum226 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum226 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum226 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145254) =
      [(69641, 2), (69642, 2), (69643, 2)])

/-- Fully split scalar CSR row 145255, above 879817. -/
theorem row_145255 : ordinaryPi (FullData.A.row (145255 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879817) := ⟨Elkies28.K28Z022.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145255 : Fin 149155) 879817
    Elkies28.K28Z022.datum227.translatedRoot Elkies28.K28Z022.datum228.translatedRoot Elkies28.K28Z022.datum229.translatedRoot
    Elkies28.K28Z022.datum227.exponent Elkies28.K28Z022.datum228.exponent Elkies28.K28Z022.datum229.exponent
    Elkies28.K28Z022.datum227.root Elkies28.K28Z022.datum228.root Elkies28.K28Z022.datum229.root
    69644 69645 69646
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum227 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum227 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum227 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum228 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum228 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum228 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum229 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum229 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum229 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69646, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145255) =
      [(69644, 2), (69645, 2), (69646, 2)])

/-- Fully split scalar CSR row 145256, above 879821. -/
theorem row_145256 : ordinaryPi (FullData.A.row (145256 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879821) := ⟨Elkies28.K28Z022.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145256 : Fin 149155) 879821
    Elkies28.K28Z022.datum230.translatedRoot Elkies28.K28Z022.datum231.translatedRoot Elkies28.K28Z022.datum232.translatedRoot
    Elkies28.K28Z022.datum230.exponent Elkies28.K28Z022.datum231.exponent Elkies28.K28Z022.datum232.exponent
    Elkies28.K28Z022.datum230.root Elkies28.K28Z022.datum231.root Elkies28.K28Z022.datum232.root
    69647 69648 69649
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum230 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum230 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum230 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum231 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum231 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum231 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum232 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum232 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum232 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69649, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145256) =
      [(69647, 2), (69648, 2), (69649, 2)])

/-- Fully split scalar CSR row 145257, above 879917. -/
theorem row_145257 : ordinaryPi (FullData.A.row (145257 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879917) := ⟨Elkies28.K28Z022.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145257 : Fin 149155) 879917
    Elkies28.K28Z022.datum237.translatedRoot Elkies28.K28Z022.datum238.translatedRoot Elkies28.K28Z022.datum239.translatedRoot
    Elkies28.K28Z022.datum237.exponent Elkies28.K28Z022.datum238.exponent Elkies28.K28Z022.datum239.exponent
    Elkies28.K28Z022.datum237.root Elkies28.K28Z022.datum238.root Elkies28.K28Z022.datum239.root
    69654 69655 69656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum237 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum237 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum237 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum238 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum238 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum238 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum239 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum239 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum239 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145257) =
      [(69654, 2), (69655, 2), (69656, 2)])

/-- Fully split scalar CSR row 145258, above 879941. -/
theorem row_145258 : ordinaryPi (FullData.A.row (145258 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879941) := ⟨Elkies28.K28Z022.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145258 : Fin 149155) 879941
    Elkies28.K28Z022.datum241.translatedRoot Elkies28.K28Z022.datum242.translatedRoot Elkies28.K28Z022.datum243.translatedRoot
    Elkies28.K28Z022.datum241.exponent Elkies28.K28Z022.datum242.exponent Elkies28.K28Z022.datum243.exponent
    Elkies28.K28Z022.datum241.root Elkies28.K28Z022.datum242.root Elkies28.K28Z022.datum243.root
    69658 69659 69660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum241 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum241 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum241 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum242 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum242 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum242 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum243 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum243 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum243 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145258) =
      [(69658, 2), (69659, 2), (69660, 2)])

/-- Fully split scalar CSR row 145259, above 879953. -/
theorem row_145259 : ordinaryPi (FullData.A.row (145259 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879953) := ⟨Elkies28.K28Z022.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145259 : Fin 149155) 879953
    Elkies28.K28Z022.datum244.translatedRoot Elkies28.K28Z022.datum245.translatedRoot Elkies28.K28Z022.datum246.translatedRoot
    Elkies28.K28Z022.datum244.exponent Elkies28.K28Z022.datum245.exponent Elkies28.K28Z022.datum246.exponent
    Elkies28.K28Z022.datum244.root Elkies28.K28Z022.datum245.root Elkies28.K28Z022.datum246.root
    69661 69662 69663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum244 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum244 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum244 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum245 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum245 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum245 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum246 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum246 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum246 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145259) =
      [(69661, 2), (69662, 2), (69663, 2)])

/-- Fully split scalar CSR row 145260, above 880067. -/
theorem row_145260 : ordinaryPi (FullData.A.row (145260 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880067) := ⟨Elkies28.K28Z022.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145260 : Fin 149155) 880067
    Elkies28.K28Z022.datum252.translatedRoot Elkies28.K28Z022.datum253.translatedRoot Elkies28.K28Z022.datum254.translatedRoot
    Elkies28.K28Z022.datum252.exponent Elkies28.K28Z022.datum253.exponent Elkies28.K28Z022.datum254.exponent
    Elkies28.K28Z022.datum252.root Elkies28.K28Z022.datum253.root Elkies28.K28Z022.datum254.root
    69669 69670 69671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum252 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum252 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum252 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum253 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum253 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum253 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum254 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum254 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum254 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145260) =
      [(69669, 2), (69670, 2), (69671, 2)])

/-- Fully split scalar CSR row 145261, above 880109. -/
theorem row_145261 : ordinaryPi (FullData.A.row (145261 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880109) := ⟨Elkies28.K28Z022.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145261 : Fin 149155) 880109
    Elkies28.K28Z022.datum256.translatedRoot Elkies28.K28Z022.datum257.translatedRoot Elkies28.K28Z022.datum258.translatedRoot
    Elkies28.K28Z022.datum256.exponent Elkies28.K28Z022.datum257.exponent Elkies28.K28Z022.datum258.exponent
    Elkies28.K28Z022.datum256.root Elkies28.K28Z022.datum257.root Elkies28.K28Z022.datum258.root
    69673 69674 69675
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum256 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum256 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum256 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum257 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum257 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum257 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum258 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum258 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum258 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69675, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145261) =
      [(69673, 2), (69674, 2), (69675, 2)])

/-- Fully split scalar CSR row 145262, above 880153. -/
theorem row_145262 : ordinaryPi (FullData.A.row (145262 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880153) := ⟨Elkies28.K28Z022.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145262 : Fin 149155) 880153
    Elkies28.K28Z022.datum260.translatedRoot Elkies28.K28Z022.datum261.translatedRoot Elkies28.K28Z022.datum262.translatedRoot
    Elkies28.K28Z022.datum260.exponent Elkies28.K28Z022.datum261.exponent Elkies28.K28Z022.datum262.exponent
    Elkies28.K28Z022.datum260.root Elkies28.K28Z022.datum261.root Elkies28.K28Z022.datum262.root
    69677 69678 69679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum260 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum260 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum260 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum261 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum261 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum261 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum262 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum262 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum262 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145262) =
      [(69677, 2), (69678, 2), (69679, 2)])

/-- Fully split scalar CSR row 145263, above 880219. -/
theorem row_145263 : ordinaryPi (FullData.A.row (145263 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880219) := ⟨Elkies28.K28Z022.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145263 : Fin 149155) 880219
    Elkies28.K28Z022.datum264.translatedRoot Elkies28.K28Z022.datum265.translatedRoot Elkies28.K28Z022.datum266.translatedRoot
    Elkies28.K28Z022.datum264.exponent Elkies28.K28Z022.datum265.exponent Elkies28.K28Z022.datum266.exponent
    Elkies28.K28Z022.datum264.root Elkies28.K28Z022.datum265.root Elkies28.K28Z022.datum266.root
    69681 69682 69683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum264 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum264 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum264 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum265 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum265 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum265 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum266 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum266 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum266 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145263) =
      [(69681, 2), (69682, 2), (69683, 2)])

/-- Fully split scalar CSR row 145264, above 880223. -/
theorem row_145264 : ordinaryPi (FullData.A.row (145264 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880223) := ⟨Elkies28.K28Z022.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145264 : Fin 149155) 880223
    Elkies28.K28Z022.datum267.translatedRoot Elkies28.K28Z022.datum268.translatedRoot Elkies28.K28Z022.datum269.translatedRoot
    Elkies28.K28Z022.datum267.exponent Elkies28.K28Z022.datum268.exponent Elkies28.K28Z022.datum269.exponent
    Elkies28.K28Z022.datum267.root Elkies28.K28Z022.datum268.root Elkies28.K28Z022.datum269.root
    69684 69685 69686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum267 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum267 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum267 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum268 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum268 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum268 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum269 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum269 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum269 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145264) =
      [(69684, 2), (69685, 2), (69686, 2)])

/-- Fully split scalar CSR row 145265, above 880283. -/
theorem row_145265 : ordinaryPi (FullData.A.row (145265 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880283) := ⟨Elkies28.K28Z022.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145265 : Fin 149155) 880283
    Elkies28.K28Z022.datum271.translatedRoot Elkies28.K28Z022.datum272.translatedRoot Elkies28.K28Z022.datum273.translatedRoot
    Elkies28.K28Z022.datum271.exponent Elkies28.K28Z022.datum272.exponent Elkies28.K28Z022.datum273.exponent
    Elkies28.K28Z022.datum271.root Elkies28.K28Z022.datum272.root Elkies28.K28Z022.datum273.root
    69688 69689 69690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum271 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum271 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum271 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum272 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum272 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum272 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum273 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum273 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum273 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145265) =
      [(69688, 2), (69689, 2), (69690, 2)])

/-- Fully split scalar CSR row 145266, above 880361. -/
theorem row_145266 : ordinaryPi (FullData.A.row (145266 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880361) := ⟨Elkies28.K28Z022.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145266 : Fin 149155) 880361
    Elkies28.K28Z022.datum278.translatedRoot Elkies28.K28Z022.datum279.translatedRoot Elkies28.K28Z022.datum280.translatedRoot
    Elkies28.K28Z022.datum278.exponent Elkies28.K28Z022.datum279.exponent Elkies28.K28Z022.datum280.exponent
    Elkies28.K28Z022.datum278.root Elkies28.K28Z022.datum279.root Elkies28.K28Z022.datum280.root
    69695 69696 69697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum278 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum278 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum278 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum279 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum279 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum279 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum280 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum280 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum280 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145266) =
      [(69695, 2), (69696, 2), (69697, 2)])

/-- Fully split scalar CSR row 145267, above 880513. -/
theorem row_145267 : ordinaryPi (FullData.A.row (145267 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880513) := ⟨Elkies28.K28Z022.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145267 : Fin 149155) 880513
    Elkies28.K28Z022.datum286.translatedRoot Elkies28.K28Z022.datum287.translatedRoot Elkies28.K28Z022.datum288.translatedRoot
    Elkies28.K28Z022.datum286.exponent Elkies28.K28Z022.datum287.exponent Elkies28.K28Z022.datum288.exponent
    Elkies28.K28Z022.datum286.root Elkies28.K28Z022.datum287.root Elkies28.K28Z022.datum288.root
    69703 69704 69705
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum286 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum286 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum286 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum287 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum287 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum287 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum288 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum288 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum288 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69705, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145267) =
      [(69703, 2), (69704, 2), (69705, 2)])

/-- Fully split scalar CSR row 145268, above 880519. -/
theorem row_145268 : ordinaryPi (FullData.A.row (145268 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880519) := ⟨Elkies28.K28Z022.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145268 : Fin 149155) 880519
    Elkies28.K28Z022.datum289.translatedRoot Elkies28.K28Z022.datum290.translatedRoot Elkies28.K28Z022.datum291.translatedRoot
    Elkies28.K28Z022.datum289.exponent Elkies28.K28Z022.datum290.exponent Elkies28.K28Z022.datum291.exponent
    Elkies28.K28Z022.datum289.root Elkies28.K28Z022.datum290.root Elkies28.K28Z022.datum291.root
    69706 69707 69708
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum289 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum289 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum289 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum290 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum290 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum290 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum291 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum291 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum291 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69708, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145268) =
      [(69706, 2), (69707, 2), (69708, 2)])

/-- Fully split scalar CSR row 145269, above 880541. -/
theorem row_145269 : ordinaryPi (FullData.A.row (145269 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880541) := ⟨Elkies28.K28Z022.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145269 : Fin 149155) 880541
    Elkies28.K28Z022.datum292.translatedRoot Elkies28.K28Z022.datum293.translatedRoot Elkies28.K28Z022.datum294.translatedRoot
    Elkies28.K28Z022.datum292.exponent Elkies28.K28Z022.datum293.exponent Elkies28.K28Z022.datum294.exponent
    Elkies28.K28Z022.datum292.root Elkies28.K28Z022.datum293.root Elkies28.K28Z022.datum294.root
    69709 69710 69711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum292 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum292 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum292 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum293 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum293 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum293 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum294 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum294 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum294 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145269) =
      [(69709, 2), (69710, 2), (69711, 2)])

/-- Fully split scalar CSR row 145270, above 880553. -/
theorem row_145270 : ordinaryPi (FullData.A.row (145270 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880553) := ⟨Elkies28.K28Z022.datum296.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145270 : Fin 149155) 880553
    Elkies28.K28Z022.datum296.translatedRoot Elkies28.K28Z022.datum297.translatedRoot Elkies28.K28Z022.datum298.translatedRoot
    Elkies28.K28Z022.datum296.exponent Elkies28.K28Z022.datum297.exponent Elkies28.K28Z022.datum298.exponent
    Elkies28.K28Z022.datum296.root Elkies28.K28Z022.datum297.root Elkies28.K28Z022.datum298.root
    69713 69714 69715
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum296 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum296 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum296 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum297 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum297 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum297 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum298 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum298 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum298 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69715, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145270) =
      [(69713, 2), (69714, 2), (69715, 2)])

/-- Fully split scalar CSR row 145271, above 880559. -/
theorem row_145271 : ordinaryPi (FullData.A.row (145271 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880559) := ⟨Elkies28.K28Z022.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145271 : Fin 149155) 880559
    Elkies28.K28Z022.datum299.translatedRoot Elkies28.K28Z022.datum300.translatedRoot Elkies28.K28Z022.datum301.translatedRoot
    Elkies28.K28Z022.datum299.exponent Elkies28.K28Z022.datum300.exponent Elkies28.K28Z022.datum301.exponent
    Elkies28.K28Z022.datum299.root Elkies28.K28Z022.datum300.root Elkies28.K28Z022.datum301.root
    69716 69717 69718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum299 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum299 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum299 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum300 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum300 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum300 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum301 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum301 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum301 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145271) =
      [(69716, 2), (69717, 2), (69718, 2)])

/-- Fully split scalar CSR row 145272, above 880661. -/
theorem row_145272 : ordinaryPi (FullData.A.row (145272 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880661) := ⟨Elkies28.K28Z022.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145272 : Fin 149155) 880661
    Elkies28.K28Z022.datum303.translatedRoot Elkies28.K28Z022.datum304.translatedRoot Elkies28.K28Z022.datum305.translatedRoot
    Elkies28.K28Z022.datum303.exponent Elkies28.K28Z022.datum304.exponent Elkies28.K28Z022.datum305.exponent
    Elkies28.K28Z022.datum303.root Elkies28.K28Z022.datum304.root Elkies28.K28Z022.datum305.root
    69720 69721 69722
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum303 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum303 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum303 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum304 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum304 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum304 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum305 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum305 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum305 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69722, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145272) =
      [(69720, 2), (69721, 2), (69722, 2)])

/-- Fully split scalar CSR row 145273, above 880673. -/
theorem row_145273 : ordinaryPi (FullData.A.row (145273 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880673) := ⟨Elkies28.K28Z022.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145273 : Fin 149155) 880673
    Elkies28.K28Z022.datum307.translatedRoot Elkies28.K28Z022.datum308.translatedRoot Elkies28.K28Z022.datum309.translatedRoot
    Elkies28.K28Z022.datum307.exponent Elkies28.K28Z022.datum308.exponent Elkies28.K28Z022.datum309.exponent
    Elkies28.K28Z022.datum307.root Elkies28.K28Z022.datum308.root Elkies28.K28Z022.datum309.root
    69724 69725 69726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum307 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum307 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum307 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum308 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum308 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum308 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum309 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum309 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum309 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145273) =
      [(69724, 2), (69725, 2), (69726, 2)])

/-- Fully split scalar CSR row 145274, above 880681. -/
theorem row_145274 : ordinaryPi (FullData.A.row (145274 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880681) := ⟨Elkies28.K28Z022.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145274 : Fin 149155) 880681
    Elkies28.K28Z022.datum310.translatedRoot Elkies28.K28Z022.datum311.translatedRoot Elkies28.K28Z022.datum312.translatedRoot
    Elkies28.K28Z022.datum310.exponent Elkies28.K28Z022.datum311.exponent Elkies28.K28Z022.datum312.exponent
    Elkies28.K28Z022.datum310.root Elkies28.K28Z022.datum311.root Elkies28.K28Z022.datum312.root
    69727 69728 69729
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum310 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum310 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum310 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum311 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum311 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum311 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum312 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum312 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum312 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69729, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145274) =
      [(69727, 2), (69728, 2), (69729, 2)])

/-- Fully split scalar CSR row 145275, above 880723. -/
theorem row_145275 : ordinaryPi (FullData.A.row (145275 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880723) := ⟨Elkies28.K28Z022.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145275 : Fin 149155) 880723
    Elkies28.K28Z022.datum315.translatedRoot Elkies28.K28Z022.datum316.translatedRoot Elkies28.K28Z022.datum317.translatedRoot
    Elkies28.K28Z022.datum315.exponent Elkies28.K28Z022.datum316.exponent Elkies28.K28Z022.datum317.exponent
    Elkies28.K28Z022.datum315.root Elkies28.K28Z022.datum316.root Elkies28.K28Z022.datum317.root
    69732 69733 69734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum315 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum315 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum315 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum316 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum316 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum316 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum317 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum317 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum317 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145275) =
      [(69732, 2), (69733, 2), (69734, 2)])

/-- Fully split scalar CSR row 145276, above 880801. -/
theorem row_145276 : ordinaryPi (FullData.A.row (145276 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880801) := ⟨Elkies28.K28Z022.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145276 : Fin 149155) 880801
    Elkies28.K28Z022.datum321.translatedRoot Elkies28.K28Z022.datum322.translatedRoot Elkies28.K28Z022.datum323.translatedRoot
    Elkies28.K28Z022.datum321.exponent Elkies28.K28Z022.datum322.exponent Elkies28.K28Z022.datum323.exponent
    Elkies28.K28Z022.datum321.root Elkies28.K28Z022.datum322.root Elkies28.K28Z022.datum323.root
    69738 69739 69740
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum321 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum321 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum321 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum322 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum322 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum322 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum323 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum323 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum323 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69740, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145276) =
      [(69738, 2), (69739, 2), (69740, 2)])

/-- Fully split scalar CSR row 145277, above 880871. -/
theorem row_145277 : ordinaryPi (FullData.A.row (145277 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880871) := ⟨Elkies28.K28Z022.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145277 : Fin 149155) 880871
    Elkies28.K28Z022.datum326.translatedRoot Elkies28.K28Z022.datum327.translatedRoot Elkies28.K28Z022.datum328.translatedRoot
    Elkies28.K28Z022.datum326.exponent Elkies28.K28Z022.datum327.exponent Elkies28.K28Z022.datum328.exponent
    Elkies28.K28Z022.datum326.root Elkies28.K28Z022.datum327.root Elkies28.K28Z022.datum328.root
    69743 69744 69745
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum326 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum326 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum326 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum327 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum327 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum327 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum328 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum328 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum328 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69745, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145277) =
      [(69743, 2), (69744, 2), (69745, 2)])

/-- Fully split scalar CSR row 145278, above 880939. -/
theorem row_145278 : ordinaryPi (FullData.A.row (145278 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880939) := ⟨Elkies28.K28Z022.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145278 : Fin 149155) 880939
    Elkies28.K28Z022.datum333.translatedRoot Elkies28.K28Z022.datum334.translatedRoot Elkies28.K28Z022.datum335.translatedRoot
    Elkies28.K28Z022.datum333.exponent Elkies28.K28Z022.datum334.exponent Elkies28.K28Z022.datum335.exponent
    Elkies28.K28Z022.datum333.root Elkies28.K28Z022.datum334.root Elkies28.K28Z022.datum335.root
    69750 69751 69752
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum333 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum333 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum333 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum334 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum334 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum334 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum335 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum335 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum335 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69752, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145278) =
      [(69750, 2), (69751, 2), (69752, 2)])

/-- Fully split scalar CSR row 145279, above 880993. -/
theorem row_145279 : ordinaryPi (FullData.A.row (145279 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 880993) := ⟨Elkies28.K28Z022.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145279 : Fin 149155) 880993
    Elkies28.K28Z022.datum338.translatedRoot Elkies28.K28Z022.datum339.translatedRoot Elkies28.K28Z022.datum340.translatedRoot
    Elkies28.K28Z022.datum338.exponent Elkies28.K28Z022.datum339.exponent Elkies28.K28Z022.datum340.exponent
    Elkies28.K28Z022.datum338.root Elkies28.K28Z022.datum339.root Elkies28.K28Z022.datum340.root
    69755 69756 69757
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum338 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum338 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum338 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum339 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum339 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum339 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum340 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum340 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum340 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69757, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145279) =
      [(69755, 2), (69756, 2), (69757, 2)])

/-- Fully split scalar CSR row 145280, above 881171. -/
theorem row_145280 : ordinaryPi (FullData.A.row (145280 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 881171) := ⟨Elkies28.K28Z022.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145280 : Fin 149155) 881171
    Elkies28.K28Z022.datum348.translatedRoot Elkies28.K28Z022.datum349.translatedRoot Elkies28.K28Z022.datum350.translatedRoot
    Elkies28.K28Z022.datum348.exponent Elkies28.K28Z022.datum349.exponent Elkies28.K28Z022.datum350.exponent
    Elkies28.K28Z022.datum348.root Elkies28.K28Z022.datum349.root Elkies28.K28Z022.datum350.root
    69765 69766 69767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum348 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum348 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum348 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum349 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum349 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum349 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum350 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum350 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum350 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145280) =
      [(69765, 2), (69766, 2), (69767, 2)])

/-- Fully split scalar CSR row 145281, above 881249. -/
theorem row_145281 : ordinaryPi (FullData.A.row (145281 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 881249) := ⟨Elkies28.K28Z022.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145281 : Fin 149155) 881249
    Elkies28.K28Z022.datum353.translatedRoot Elkies28.K28Z022.datum354.translatedRoot Elkies28.K28Z022.datum355.translatedRoot
    Elkies28.K28Z022.datum353.exponent Elkies28.K28Z022.datum354.exponent Elkies28.K28Z022.datum355.exponent
    Elkies28.K28Z022.datum353.root Elkies28.K28Z022.datum354.root Elkies28.K28Z022.datum355.root
    69770 69771 69772
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum353 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum353 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum353 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum354 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum354 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum354 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum355 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum355 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum355 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69772, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145281) =
      [(69770, 2), (69771, 2), (69772, 2)])

/-- Fully split scalar CSR row 145282, above 881327. -/
theorem row_145282 : ordinaryPi (FullData.A.row (145282 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 881327) := ⟨Elkies28.K28Z022.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145282 : Fin 149155) 881327
    Elkies28.K28Z022.datum359.translatedRoot Elkies28.K28Z022.datum360.translatedRoot Elkies28.K28Z022.datum361.translatedRoot
    Elkies28.K28Z022.datum359.exponent Elkies28.K28Z022.datum360.exponent Elkies28.K28Z022.datum361.exponent
    Elkies28.K28Z022.datum359.root Elkies28.K28Z022.datum360.root Elkies28.K28Z022.datum361.root
    69776 69777 69778
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum359 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum359 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum359 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum360 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum360 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum360 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum361 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum361 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum361 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69778, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145282) =
      [(69776, 2), (69777, 2), (69778, 2)])

/-- Fully split scalar CSR row 145283, above 881333. -/
theorem row_145283 : ordinaryPi (FullData.A.row (145283 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 881333) := ⟨Elkies28.K28Z022.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145283 : Fin 149155) 881333
    Elkies28.K28Z022.datum362.translatedRoot Elkies28.K28Z022.datum363.translatedRoot Elkies28.K28Z022.datum364.translatedRoot
    Elkies28.K28Z022.datum362.exponent Elkies28.K28Z022.datum363.exponent Elkies28.K28Z022.datum364.exponent
    Elkies28.K28Z022.datum362.root Elkies28.K28Z022.datum363.root Elkies28.K28Z022.datum364.root
    69779 69780 69781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum362 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum362 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum362 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum363 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum363 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum363 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum364 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum364 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum364 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145283) =
      [(69779, 2), (69780, 2), (69781, 2)])

/-- Fully split scalar CSR row 145284, above 881471. -/
theorem row_145284 : ordinaryPi (FullData.A.row (145284 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 881471) := ⟨Elkies28.K28Z022.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145284 : Fin 149155) 881471
    Elkies28.K28Z022.datum371.translatedRoot Elkies28.K28Z022.datum372.translatedRoot Elkies28.K28Z022.datum373.translatedRoot
    Elkies28.K28Z022.datum371.exponent Elkies28.K28Z022.datum372.exponent Elkies28.K28Z022.datum373.exponent
    Elkies28.K28Z022.datum371.root Elkies28.K28Z022.datum372.root Elkies28.K28Z022.datum373.root
    69788 69789 69790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum371 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum371 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum371 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum372 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum372 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum372 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum373 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum373 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum373 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145284) =
      [(69788, 2), (69789, 2), (69790, 2)])

/-- Fully split scalar CSR row 145285, above 881539. -/
theorem row_145285 : ordinaryPi (FullData.A.row (145285 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 881539) := ⟨Elkies28.K28Z022.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145285 : Fin 149155) 881539
    Elkies28.K28Z022.datum379.translatedRoot Elkies28.K28Z022.datum380.translatedRoot Elkies28.K28Z022.datum381.translatedRoot
    Elkies28.K28Z022.datum379.exponent Elkies28.K28Z022.datum380.exponent Elkies28.K28Z022.datum381.exponent
    Elkies28.K28Z022.datum379.root Elkies28.K28Z022.datum380.root Elkies28.K28Z022.datum381.root
    69796 69797 69798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum379 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum379 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum379 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum380 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum380 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum380 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum381 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum381 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum381 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145285) =
      [(69796, 2), (69797, 2), (69798, 2)])

/-- Fully split scalar CSR row 145286, above 881711. -/
theorem row_145286 : ordinaryPi (FullData.A.row (145286 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 881711) := ⟨Elkies28.K28Z022.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145286 : Fin 149155) 881711
    Elkies28.K28Z022.datum389.translatedRoot Elkies28.K28Z022.datum390.translatedRoot Elkies28.K28Z022.datum391.translatedRoot
    Elkies28.K28Z022.datum389.exponent Elkies28.K28Z022.datum390.exponent Elkies28.K28Z022.datum391.exponent
    Elkies28.K28Z022.datum389.root Elkies28.K28Z022.datum390.root Elkies28.K28Z022.datum391.root
    69806 69807 69808
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum389 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum389 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum389 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum390 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum390 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum390 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum391 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum391 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum391 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69808, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145286) =
      [(69806, 2), (69807, 2), (69808, 2)])

/-- Fully split scalar CSR row 145287, above 881743. -/
theorem row_145287 : ordinaryPi (FullData.A.row (145287 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 881743) := ⟨Elkies28.K28Z022.datum393.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145287 : Fin 149155) 881743
    Elkies28.K28Z022.datum393.translatedRoot Elkies28.K28Z022.datum394.translatedRoot Elkies28.K28Z022.datum395.translatedRoot
    Elkies28.K28Z022.datum393.exponent Elkies28.K28Z022.datum394.exponent Elkies28.K28Z022.datum395.exponent
    Elkies28.K28Z022.datum393.root Elkies28.K28Z022.datum394.root Elkies28.K28Z022.datum395.root
    69810 69811 69812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum393 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum393 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum393 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum394 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum394 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum394 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum395 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum395 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum395 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145287) =
      [(69810, 2), (69811, 2), (69812, 2)])

/-- Fully split scalar CSR row 145288, above 881899. -/
theorem row_145288 : ordinaryPi (FullData.A.row (145288 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 881899) := ⟨Elkies28.K28Z022.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145288 : Fin 149155) 881899
    Elkies28.K28Z022.datum399.translatedRoot Elkies28.K28Z022.datum400.translatedRoot Elkies28.K28Z022.datum401.translatedRoot
    Elkies28.K28Z022.datum399.exponent Elkies28.K28Z022.datum400.exponent Elkies28.K28Z022.datum401.exponent
    Elkies28.K28Z022.datum399.root Elkies28.K28Z022.datum400.root Elkies28.K28Z022.datum401.root
    69816 69817 69818
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum399 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum399 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum399 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum400 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum400 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum400 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum401 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum401 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum401 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69818, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145288) =
      [(69816, 2), (69817, 2), (69818, 2)])

/-- Fully split scalar CSR row 145289, above 881911. -/
theorem row_145289 : ordinaryPi (FullData.A.row (145289 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 881911) := ⟨Elkies28.K28Z022.datum402.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145289 : Fin 149155) 881911
    Elkies28.K28Z022.datum402.translatedRoot Elkies28.K28Z022.datum403.translatedRoot Elkies28.K28Z022.datum404.translatedRoot
    Elkies28.K28Z022.datum402.exponent Elkies28.K28Z022.datum403.exponent Elkies28.K28Z022.datum404.exponent
    Elkies28.K28Z022.datum402.root Elkies28.K28Z022.datum403.root Elkies28.K28Z022.datum404.root
    69819 69820 69821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum402 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum402 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum402 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum403 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum403 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum403 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum404 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum404 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum404 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145289) =
      [(69819, 2), (69820, 2), (69821, 2)])

/-- Fully split scalar CSR row 145290, above 882047. -/
theorem row_145290 : ordinaryPi (FullData.A.row (145290 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 882047) := ⟨Elkies28.K28Z022.datum412.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145290 : Fin 149155) 882047
    Elkies28.K28Z022.datum412.translatedRoot Elkies28.K28Z022.datum413.translatedRoot Elkies28.K28Z022.datum414.translatedRoot
    Elkies28.K28Z022.datum412.exponent Elkies28.K28Z022.datum413.exponent Elkies28.K28Z022.datum414.exponent
    Elkies28.K28Z022.datum412.root Elkies28.K28Z022.datum413.root Elkies28.K28Z022.datum414.root
    69829 69830 69831
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum412 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum412 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum412 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum413 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum413 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum413 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum414 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum414 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum414 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum414 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum414 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69831, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145290) =
      [(69829, 2), (69830, 2), (69831, 2)])

/-- Fully split scalar CSR row 145291, above 882103. -/
theorem row_145291 : ordinaryPi (FullData.A.row (145291 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 882103) := ⟨Elkies28.K28Z022.datum417.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145291 : Fin 149155) 882103
    Elkies28.K28Z022.datum417.translatedRoot Elkies28.K28Z022.datum418.translatedRoot Elkies28.K28Z022.datum419.translatedRoot
    Elkies28.K28Z022.datum417.exponent Elkies28.K28Z022.datum418.exponent Elkies28.K28Z022.datum419.exponent
    Elkies28.K28Z022.datum417.root Elkies28.K28Z022.datum418.root Elkies28.K28Z022.datum419.root
    69834 69835 69836
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum417 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum417 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum417 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum418 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum418 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum418 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum419 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum419 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum419 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69836, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145291) =
      [(69834, 2), (69835, 2), (69836, 2)])

/-- Fully split scalar CSR row 145292, above 882247. -/
theorem row_145292 : ordinaryPi (FullData.A.row (145292 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 882247) := ⟨Elkies28.K28Z022.datum425.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145292 : Fin 149155) 882247
    Elkies28.K28Z022.datum425.translatedRoot Elkies28.K28Z022.datum426.translatedRoot Elkies28.K28Z022.datum427.translatedRoot
    Elkies28.K28Z022.datum425.exponent Elkies28.K28Z022.datum426.exponent Elkies28.K28Z022.datum427.exponent
    Elkies28.K28Z022.datum425.root Elkies28.K28Z022.datum426.root Elkies28.K28Z022.datum427.root
    69842 69843 69844
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum425 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum425 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum425 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum426 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum426 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum426 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum427 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum427 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum427 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69844, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145292) =
      [(69842, 2), (69843, 2), (69844, 2)])

/-- Fully split scalar CSR row 145293, above 882491. -/
theorem row_145293 : ordinaryPi (FullData.A.row (145293 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 882491) := ⟨Elkies28.K28Z022.datum435.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145293 : Fin 149155) 882491
    Elkies28.K28Z022.datum435.translatedRoot Elkies28.K28Z022.datum436.translatedRoot Elkies28.K28Z022.datum437.translatedRoot
    Elkies28.K28Z022.datum435.exponent Elkies28.K28Z022.datum436.exponent Elkies28.K28Z022.datum437.exponent
    Elkies28.K28Z022.datum435.root Elkies28.K28Z022.datum436.root Elkies28.K28Z022.datum437.root
    69852 69853 69854
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum435 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum435 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum435 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum436 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum436 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum436 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum437 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum437 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum437 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69854, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145293) =
      [(69852, 2), (69853, 2), (69854, 2)])

/-- Fully split scalar CSR row 145294, above 882593. -/
theorem row_145294 : ordinaryPi (FullData.A.row (145294 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 882593) := ⟨Elkies28.K28Z022.datum441.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145294 : Fin 149155) 882593
    Elkies28.K28Z022.datum441.translatedRoot Elkies28.K28Z022.datum442.translatedRoot Elkies28.K28Z022.datum443.translatedRoot
    Elkies28.K28Z022.datum441.exponent Elkies28.K28Z022.datum442.exponent Elkies28.K28Z022.datum443.exponent
    Elkies28.K28Z022.datum441.root Elkies28.K28Z022.datum442.root Elkies28.K28Z022.datum443.root
    69858 69859 69860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum441 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum441 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum441 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum442 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum442 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum442 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum443 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum443 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum443 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145294) =
      [(69858, 2), (69859, 2), (69860, 2)])

/-- Fully split scalar CSR row 145295, above 882727. -/
theorem row_145295 : ordinaryPi (FullData.A.row (145295 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 882727) := ⟨Elkies28.K28Z022.datum449.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145295 : Fin 149155) 882727
    Elkies28.K28Z022.datum449.translatedRoot Elkies28.K28Z022.datum450.translatedRoot Elkies28.K28Z022.datum451.translatedRoot
    Elkies28.K28Z022.datum449.exponent Elkies28.K28Z022.datum450.exponent Elkies28.K28Z022.datum451.exponent
    Elkies28.K28Z022.datum449.root Elkies28.K28Z022.datum450.root Elkies28.K28Z022.datum451.root
    69866 69867 69868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum449 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum449 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum449 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum450 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum450 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum450 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum451 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum451 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum451 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145295) =
      [(69866, 2), (69867, 2), (69868, 2)])

/-- Fully split scalar CSR row 145296, above 882913. -/
theorem row_145296 : ordinaryPi (FullData.A.row (145296 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 882913) := ⟨Elkies28.K28Z022.datum460.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145296 : Fin 149155) 882913
    Elkies28.K28Z022.datum460.translatedRoot Elkies28.K28Z022.datum461.translatedRoot Elkies28.K28Z022.datum462.translatedRoot
    Elkies28.K28Z022.datum460.exponent Elkies28.K28Z022.datum461.exponent Elkies28.K28Z022.datum462.exponent
    Elkies28.K28Z022.datum460.root Elkies28.K28Z022.datum461.root Elkies28.K28Z022.datum462.root
    69877 69878 69879
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum460 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum460 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum460 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum461 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum461 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum461 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum462 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum462 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum462 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69879, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145296) =
      [(69877, 2), (69878, 2), (69879, 2)])

/-- Fully split scalar CSR row 145297, above 882961. -/
theorem row_145297 : ordinaryPi (FullData.A.row (145297 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 882961) := ⟨Elkies28.K28Z022.datum465.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145297 : Fin 149155) 882961
    Elkies28.K28Z022.datum465.translatedRoot Elkies28.K28Z022.datum466.translatedRoot Elkies28.K28Z022.datum467.translatedRoot
    Elkies28.K28Z022.datum465.exponent Elkies28.K28Z022.datum466.exponent Elkies28.K28Z022.datum467.exponent
    Elkies28.K28Z022.datum465.root Elkies28.K28Z022.datum466.root Elkies28.K28Z022.datum467.root
    69882 69883 69884
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum465 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum465 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum465 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum466 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum466 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum466 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum466 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum466 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum467 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum467 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum467 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69884, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145297) =
      [(69882, 2), (69883, 2), (69884, 2)])

/-- Fully split scalar CSR row 145298, above 882967. -/
theorem row_145298 : ordinaryPi (FullData.A.row (145298 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 882967) := ⟨Elkies28.K28Z022.datum468.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145298 : Fin 149155) 882967
    Elkies28.K28Z022.datum468.translatedRoot Elkies28.K28Z022.datum469.translatedRoot Elkies28.K28Z022.datum470.translatedRoot
    Elkies28.K28Z022.datum468.exponent Elkies28.K28Z022.datum469.exponent Elkies28.K28Z022.datum470.exponent
    Elkies28.K28Z022.datum468.root Elkies28.K28Z022.datum469.root Elkies28.K28Z022.datum470.root
    69885 69886 69887
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum468 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum468 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum468 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum469 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum469 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum469 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum470 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum470 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum470 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69887, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145298) =
      [(69885, 2), (69886, 2), (69887, 2)])

/-- Fully split scalar CSR row 145299, above 883093. -/
theorem row_145299 : ordinaryPi (FullData.A.row (145299 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 883093) := ⟨Elkies28.K28Z022.datum474.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145299 : Fin 149155) 883093
    Elkies28.K28Z022.datum474.translatedRoot Elkies28.K28Z022.datum475.translatedRoot Elkies28.K28Z022.datum476.translatedRoot
    Elkies28.K28Z022.datum474.exponent Elkies28.K28Z022.datum475.exponent Elkies28.K28Z022.datum476.exponent
    Elkies28.K28Z022.datum474.root Elkies28.K28Z022.datum475.root Elkies28.K28Z022.datum476.root
    69891 69892 69893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum474 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum474 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum474 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum475 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum475 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum475 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum476 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum476 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum476 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145299) =
      [(69891, 2), (69892, 2), (69893, 2)])

/-- Fully split scalar CSR row 145300, above 883229. -/
theorem row_145300 : ordinaryPi (FullData.A.row (145300 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 883229) := ⟨Elkies28.K28Z022.datum482.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145300 : Fin 149155) 883229
    Elkies28.K28Z022.datum482.translatedRoot Elkies28.K28Z022.datum483.translatedRoot Elkies28.K28Z022.datum484.translatedRoot
    Elkies28.K28Z022.datum482.exponent Elkies28.K28Z022.datum483.exponent Elkies28.K28Z022.datum484.exponent
    Elkies28.K28Z022.datum482.root Elkies28.K28Z022.datum483.root Elkies28.K28Z022.datum484.root
    69899 69900 69901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum482 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum482 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum482 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum483 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum483 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum483 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum484 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum484 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum484 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145300) =
      [(69899, 2), (69900, 2), (69901, 2)])

/-- Fully split scalar CSR row 145301, above 883241. -/
theorem row_145301 : ordinaryPi (FullData.A.row (145301 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 883241) := ⟨Elkies28.K28Z022.datum487.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145301 : Fin 149155) 883241
    Elkies28.K28Z022.datum487.translatedRoot Elkies28.K28Z022.datum488.translatedRoot Elkies28.K28Z022.datum489.translatedRoot
    Elkies28.K28Z022.datum487.exponent Elkies28.K28Z022.datum488.exponent Elkies28.K28Z022.datum489.exponent
    Elkies28.K28Z022.datum487.root Elkies28.K28Z022.datum488.root Elkies28.K28Z022.datum489.root
    69904 69905 69906
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum487 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum487 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum487 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum488 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum488 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum488 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum489 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum489 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum489 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69906, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145301) =
      [(69904, 2), (69905, 2), (69906, 2)])

/-- Fully split scalar CSR row 145302, above 883249. -/
theorem row_145302 : ordinaryPi (FullData.A.row (145302 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 883249) := ⟨Elkies28.K28Z022.datum490.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145302 : Fin 149155) 883249
    Elkies28.K28Z022.datum490.translatedRoot Elkies28.K28Z022.datum491.translatedRoot Elkies28.K28Z022.datum492.translatedRoot
    Elkies28.K28Z022.datum490.exponent Elkies28.K28Z022.datum491.exponent Elkies28.K28Z022.datum492.exponent
    Elkies28.K28Z022.datum490.root Elkies28.K28Z022.datum491.root Elkies28.K28Z022.datum492.root
    69907 69908 69909
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum490 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum490 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum490 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum491 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum491 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum491 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum492 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum492 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum492 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69909, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145302) =
      [(69907, 2), (69908, 2), (69909, 2)])

/-- Fully split scalar CSR row 145303, above 883273. -/
theorem row_145303 : ordinaryPi (FullData.A.row (145303 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 883273) := ⟨Elkies28.K28Z022.datum493.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145303 : Fin 149155) 883273
    Elkies28.K28Z022.datum493.translatedRoot Elkies28.K28Z022.datum494.translatedRoot Elkies28.K28Z022.datum495.translatedRoot
    Elkies28.K28Z022.datum493.exponent Elkies28.K28Z022.datum494.exponent Elkies28.K28Z022.datum495.exponent
    Elkies28.K28Z022.datum493.root Elkies28.K28Z022.datum494.root Elkies28.K28Z022.datum495.root
    69910 69911 69912
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum493 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum493 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum493 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum494 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum494 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum494 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum495 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum495 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum495 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69912, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145303) =
      [(69910, 2), (69911, 2), (69912, 2)])

/-- Fully split scalar CSR row 145304, above 883423. -/
theorem row_145304 : ordinaryPi (FullData.A.row (145304 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 883423) := ⟨Elkies28.K28Z022.datum501.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145304 : Fin 149155) 883423
    Elkies28.K28Z022.datum501.translatedRoot Elkies28.K28Z022.datum502.translatedRoot Elkies28.K28Z022.datum503.translatedRoot
    Elkies28.K28Z022.datum501.exponent Elkies28.K28Z022.datum502.exponent Elkies28.K28Z022.datum503.exponent
    Elkies28.K28Z022.datum501.root Elkies28.K28Z022.datum502.root Elkies28.K28Z022.datum503.root
    69918 69919 69920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum501 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum501 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum501 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum502 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum502 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum502 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum503 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum503 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum503 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145304) =
      [(69918, 2), (69919, 2), (69920, 2)])

/-- Fully split scalar CSR row 145305, above 883433. -/
theorem row_145305 : ordinaryPi (FullData.A.row (145305 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 883433) := ⟨Elkies28.K28Z022.datum505.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145305 : Fin 149155) 883433
    Elkies28.K28Z022.datum505.translatedRoot Elkies28.K28Z022.datum506.translatedRoot Elkies28.K28Z022.datum507.translatedRoot
    Elkies28.K28Z022.datum505.exponent Elkies28.K28Z022.datum506.exponent Elkies28.K28Z022.datum507.exponent
    Elkies28.K28Z022.datum505.root Elkies28.K28Z022.datum506.root Elkies28.K28Z022.datum507.root
    69922 69923 69924
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum505 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum505 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum505 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum506 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum506 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum506 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum507 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum507 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum507 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69924, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145305) =
      [(69922, 2), (69923, 2), (69924, 2)])

/-- Fully split scalar CSR row 145306, above 883579. -/
theorem row_145306 : ordinaryPi (FullData.A.row (145306 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 883579) := ⟨Elkies28.K28Z022.datum513.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145306 : Fin 149155) 883579
    Elkies28.K28Z022.datum513.translatedRoot Elkies28.K28Z022.datum514.translatedRoot Elkies28.K28Z022.datum515.translatedRoot
    Elkies28.K28Z022.datum513.exponent Elkies28.K28Z022.datum514.exponent Elkies28.K28Z022.datum515.exponent
    Elkies28.K28Z022.datum513.root Elkies28.K28Z022.datum514.root Elkies28.K28Z022.datum515.root
    69930 69931 69932
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum513 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum513 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum513 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum514 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum514 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum514 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum515 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum515 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum515 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69932, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145306) =
      [(69930, 2), (69931, 2), (69932, 2)])

/-- Fully split scalar CSR row 145307, above 883639. -/
theorem row_145307 : ordinaryPi (FullData.A.row (145307 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 883639) := ⟨Elkies28.K28Z022.datum518.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145307 : Fin 149155) 883639
    Elkies28.K28Z022.datum518.translatedRoot Elkies28.K28Z022.datum519.translatedRoot Elkies28.K28Z022.datum520.translatedRoot
    Elkies28.K28Z022.datum518.exponent Elkies28.K28Z022.datum519.exponent Elkies28.K28Z022.datum520.exponent
    Elkies28.K28Z022.datum518.root Elkies28.K28Z022.datum519.root Elkies28.K28Z022.datum520.root
    69935 69936 69937
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum518 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum518 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum518 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum519 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum519 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum519 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum520 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum520 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum520 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69937, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145307) =
      [(69935, 2), (69936, 2), (69937, 2)])

/-- Fully split scalar CSR row 145308, above 883703. -/
theorem row_145308 : ordinaryPi (FullData.A.row (145308 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 883703) := ⟨Elkies28.K28Z022.datum525.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145308 : Fin 149155) 883703
    Elkies28.K28Z022.datum525.translatedRoot Elkies28.K28Z022.datum526.translatedRoot Elkies28.K28Z022.datum527.translatedRoot
    Elkies28.K28Z022.datum525.exponent Elkies28.K28Z022.datum526.exponent Elkies28.K28Z022.datum527.exponent
    Elkies28.K28Z022.datum525.root Elkies28.K28Z022.datum526.root Elkies28.K28Z022.datum527.root
    69942 69943 69944
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum525 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum525 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum525 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum526 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum526 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum526 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum527 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum527 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum527 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69944, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145308) =
      [(69942, 2), (69943, 2), (69944, 2)])

/-- Fully split scalar CSR row 145309, above 883877. -/
theorem row_145309 : ordinaryPi (FullData.A.row (145309 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 883877) := ⟨Elkies28.K28Z022.datum535.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145309 : Fin 149155) 883877
    Elkies28.K28Z022.datum535.translatedRoot Elkies28.K28Z022.datum536.translatedRoot Elkies28.K28Z022.datum537.translatedRoot
    Elkies28.K28Z022.datum535.exponent Elkies28.K28Z022.datum536.exponent Elkies28.K28Z022.datum537.exponent
    Elkies28.K28Z022.datum535.root Elkies28.K28Z022.datum536.root Elkies28.K28Z022.datum537.root
    69952 69953 69954
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum535 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum535 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum535 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum536 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum536 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum536 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum537 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum537 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum537 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69954, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145309) =
      [(69952, 2), (69953, 2), (69954, 2)])

/-- Fully split scalar CSR row 145310, above 883973. -/
theorem row_145310 : ordinaryPi (FullData.A.row (145310 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 883973) := ⟨Elkies28.K28Z022.datum541.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145310 : Fin 149155) 883973
    Elkies28.K28Z022.datum541.translatedRoot Elkies28.K28Z022.datum542.translatedRoot Elkies28.K28Z022.datum543.translatedRoot
    Elkies28.K28Z022.datum541.exponent Elkies28.K28Z022.datum542.exponent Elkies28.K28Z022.datum543.exponent
    Elkies28.K28Z022.datum541.root Elkies28.K28Z022.datum542.root Elkies28.K28Z022.datum543.root
    69958 69959 69960
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum541 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum541 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum541 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum542 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum542 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum542 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum543 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum543 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum543 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69960, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145310) =
      [(69958, 2), (69959, 2), (69960, 2)])

/-- Fully split scalar CSR row 145311, above 884183. -/
theorem row_145311 : ordinaryPi (FullData.A.row (145311 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 884183) := ⟨Elkies28.K28Z022.datum552.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145311 : Fin 149155) 884183
    Elkies28.K28Z022.datum552.translatedRoot Elkies28.K28Z022.datum553.translatedRoot Elkies28.K28Z022.datum554.translatedRoot
    Elkies28.K28Z022.datum552.exponent Elkies28.K28Z022.datum553.exponent Elkies28.K28Z022.datum554.exponent
    Elkies28.K28Z022.datum552.root Elkies28.K28Z022.datum553.root Elkies28.K28Z022.datum554.root
    69969 69970 69971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum552 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum552 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum552 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum553 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum553 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum553 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum554 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum554 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum554 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145311) =
      [(69969, 2), (69970, 2), (69971, 2)])

/-- Fully split scalar CSR row 145312, above 884293. -/
theorem row_145312 : ordinaryPi (FullData.A.row (145312 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 884293) := ⟨Elkies28.K28Z022.datum557.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145312 : Fin 149155) 884293
    Elkies28.K28Z022.datum557.translatedRoot Elkies28.K28Z022.datum558.translatedRoot Elkies28.K28Z022.datum559.translatedRoot
    Elkies28.K28Z022.datum557.exponent Elkies28.K28Z022.datum558.exponent Elkies28.K28Z022.datum559.exponent
    Elkies28.K28Z022.datum557.root Elkies28.K28Z022.datum558.root Elkies28.K28Z022.datum559.root
    69974 69975 69976
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum557 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum557 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum557 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum558 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum558 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum558 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum559 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum559 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum559 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69976, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145312) =
      [(69974, 2), (69975, 2), (69976, 2)])

/-- Fully split scalar CSR row 145313, above 884341. -/
theorem row_145313 : ordinaryPi (FullData.A.row (145313 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 884341) := ⟨Elkies28.K28Z022.datum563.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145313 : Fin 149155) 884341
    Elkies28.K28Z022.datum563.translatedRoot Elkies28.K28Z022.datum564.translatedRoot Elkies28.K28Z022.datum565.translatedRoot
    Elkies28.K28Z022.datum563.exponent Elkies28.K28Z022.datum564.exponent Elkies28.K28Z022.datum565.exponent
    Elkies28.K28Z022.datum563.root Elkies28.K28Z022.datum564.root Elkies28.K28Z022.datum565.root
    69980 69981 69982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum563 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum563 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum563 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum564 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum564 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum564 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum565 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum565 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum565 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145313) =
      [(69980, 2), (69981, 2), (69982, 2)])

/-- Fully split scalar CSR row 145314, above 884423. -/
theorem row_145314 : ordinaryPi (FullData.A.row (145314 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 884423) := ⟨Elkies28.K28Z022.datum571.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145314 : Fin 149155) 884423
    Elkies28.K28Z022.datum571.translatedRoot Elkies28.K28Z022.datum572.translatedRoot Elkies28.K28Z022.datum573.translatedRoot
    Elkies28.K28Z022.datum571.exponent Elkies28.K28Z022.datum572.exponent Elkies28.K28Z022.datum573.exponent
    Elkies28.K28Z022.datum571.root Elkies28.K28Z022.datum572.root Elkies28.K28Z022.datum573.root
    69988 69989 69990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum571 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum571 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum571 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum572 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum572 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum572 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum573 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum573 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum573 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145314) =
      [(69988, 2), (69989, 2), (69990, 2)])

/-- Fully split scalar CSR row 145315, above 884483. -/
theorem row_145315 : ordinaryPi (FullData.A.row (145315 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 884483) := ⟨Elkies28.K28Z022.datum576.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145315 : Fin 149155) 884483
    Elkies28.K28Z022.datum576.translatedRoot Elkies28.K28Z022.datum577.translatedRoot Elkies28.K28Z022.datum578.translatedRoot
    Elkies28.K28Z022.datum576.exponent Elkies28.K28Z022.datum577.exponent Elkies28.K28Z022.datum578.exponent
    Elkies28.K28Z022.datum576.root Elkies28.K28Z022.datum577.root Elkies28.K28Z022.datum578.root
    69993 69994 69995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum576 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum576 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum576 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum577 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum577 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum577 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum578 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum578 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum578 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145315) =
      [(69993, 2), (69994, 2), (69995, 2)])

/-- Fully split scalar CSR row 145316, above 884579. -/
theorem row_145316 : ordinaryPi (FullData.A.row (145316 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 884579) := ⟨Elkies28.K28Z022.datum582.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145316 : Fin 149155) 884579
    Elkies28.K28Z022.datum582.translatedRoot Elkies28.K28Z022.datum583.translatedRoot Elkies28.K28Z022.datum584.translatedRoot
    Elkies28.K28Z022.datum582.exponent Elkies28.K28Z022.datum583.exponent Elkies28.K28Z022.datum584.exponent
    Elkies28.K28Z022.datum582.root Elkies28.K28Z022.datum583.root Elkies28.K28Z022.datum584.root
    69999 70000 70001
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum582 ∈ Elkies28.K28C349.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum582 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum582 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum583 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum583 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum583 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum584 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum584 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum584 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70001, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145316) =
      [(69999, 2), (70000, 2), (70001, 2)])

/-- Fully split scalar CSR row 145317, above 884593. -/
theorem row_145317 : ordinaryPi (FullData.A.row (145317 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 884593) := ⟨Elkies28.K28Z022.datum586.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145317 : Fin 149155) 884593
    Elkies28.K28Z022.datum586.translatedRoot Elkies28.K28Z022.datum587.translatedRoot Elkies28.K28Z022.datum588.translatedRoot
    Elkies28.K28Z022.datum586.exponent Elkies28.K28Z022.datum587.exponent Elkies28.K28Z022.datum588.exponent
    Elkies28.K28Z022.datum586.root Elkies28.K28Z022.datum587.root Elkies28.K28Z022.datum588.root
    70003 70004 70005
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum586 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum586 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum586 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum587 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum587 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum587 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum588 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum588 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum588 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70005, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145317) =
      [(70003, 2), (70004, 2), (70005, 2)])

/-- Fully split scalar CSR row 145318, above 884827. -/
theorem row_145318 : ordinaryPi (FullData.A.row (145318 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 884827) := ⟨Elkies28.K28Z022.datum595.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145318 : Fin 149155) 884827
    Elkies28.K28Z022.datum595.translatedRoot Elkies28.K28Z022.datum596.translatedRoot Elkies28.K28Z022.datum597.translatedRoot
    Elkies28.K28Z022.datum595.exponent Elkies28.K28Z022.datum596.exponent Elkies28.K28Z022.datum597.exponent
    Elkies28.K28Z022.datum595.root Elkies28.K28Z022.datum596.root Elkies28.K28Z022.datum597.root
    70012 70013 70014
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum595 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum595 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum595 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum596 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum596 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum596 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum597 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum597 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum597 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70014, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145318) =
      [(70012, 2), (70013, 2), (70014, 2)])

/-- Fully split scalar CSR row 145319, above 884831. -/
theorem row_145319 : ordinaryPi (FullData.A.row (145319 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 884831) := ⟨Elkies28.K28Z022.datum598.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145319 : Fin 149155) 884831
    Elkies28.K28Z022.datum598.translatedRoot Elkies28.K28Z022.datum599.translatedRoot Elkies28.K28Z022.datum600.translatedRoot
    Elkies28.K28Z022.datum598.exponent Elkies28.K28Z022.datum599.exponent Elkies28.K28Z022.datum600.exponent
    Elkies28.K28Z022.datum598.root Elkies28.K28Z022.datum599.root Elkies28.K28Z022.datum600.root
    70015 70016 70017
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum598 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum598 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum598 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum599 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum599 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum599 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum600 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum600 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum600 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70017, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145319) =
      [(70015, 2), (70016, 2), (70017, 2)])

/-- Fully split scalar CSR row 145320, above 884899. -/
theorem row_145320 : ordinaryPi (FullData.A.row (145320 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 884899) := ⟨Elkies28.K28Z022.datum603.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145320 : Fin 149155) 884899
    Elkies28.K28Z022.datum603.translatedRoot Elkies28.K28Z022.datum604.translatedRoot Elkies28.K28Z022.datum605.translatedRoot
    Elkies28.K28Z022.datum603.exponent Elkies28.K28Z022.datum604.exponent Elkies28.K28Z022.datum605.exponent
    Elkies28.K28Z022.datum603.root Elkies28.K28Z022.datum604.root Elkies28.K28Z022.datum605.root
    70020 70021 70022
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum603 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum603 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum603 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum604 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum604 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum604 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum605 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum605 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum605 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70022, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145320) =
      [(70020, 2), (70021, 2), (70022, 2)])

/-- Fully split scalar CSR row 145321, above 884951. -/
theorem row_145321 : ordinaryPi (FullData.A.row (145321 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 884951) := ⟨Elkies28.K28Z022.datum607.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145321 : Fin 149155) 884951
    Elkies28.K28Z022.datum607.translatedRoot Elkies28.K28Z022.datum608.translatedRoot Elkies28.K28Z022.datum609.translatedRoot
    Elkies28.K28Z022.datum607.exponent Elkies28.K28Z022.datum608.exponent Elkies28.K28Z022.datum609.exponent
    Elkies28.K28Z022.datum607.root Elkies28.K28Z022.datum608.root Elkies28.K28Z022.datum609.root
    70024 70025 70026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum607 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum607 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum607 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum608 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum608 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum608 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum609 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum609 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum609 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145321) =
      [(70024, 2), (70025, 2), (70026, 2)])

/-- Fully split scalar CSR row 145322, above 884959. -/
theorem row_145322 : ordinaryPi (FullData.A.row (145322 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 884959) := ⟨Elkies28.K28Z022.datum610.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145322 : Fin 149155) 884959
    Elkies28.K28Z022.datum610.translatedRoot Elkies28.K28Z022.datum611.translatedRoot Elkies28.K28Z022.datum612.translatedRoot
    Elkies28.K28Z022.datum610.exponent Elkies28.K28Z022.datum611.exponent Elkies28.K28Z022.datum612.exponent
    Elkies28.K28Z022.datum610.root Elkies28.K28Z022.datum611.root Elkies28.K28Z022.datum612.root
    70027 70028 70029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum610 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum610 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum610 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum611 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum611 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum611 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum612 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum612 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum612 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145322) =
      [(70027, 2), (70028, 2), (70029, 2)])

/-- Fully split scalar CSR row 145323, above 885023. -/
theorem row_145323 : ordinaryPi (FullData.A.row (145323 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885023) := ⟨Elkies28.K28Z022.datum616.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145323 : Fin 149155) 885023
    Elkies28.K28Z022.datum616.translatedRoot Elkies28.K28Z022.datum617.translatedRoot Elkies28.K28Z022.datum618.translatedRoot
    Elkies28.K28Z022.datum616.exponent Elkies28.K28Z022.datum617.exponent Elkies28.K28Z022.datum618.exponent
    Elkies28.K28Z022.datum616.root Elkies28.K28Z022.datum617.root Elkies28.K28Z022.datum618.root
    70033 70034 70035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum616 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum616 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum616 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum617 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum617 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum617 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum618 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum618 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum618 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145323) =
      [(70033, 2), (70034, 2), (70035, 2)])

/-- Fully split scalar CSR row 145324, above 885083. -/
theorem row_145324 : ordinaryPi (FullData.A.row (145324 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885083) := ⟨Elkies28.K28Z022.datum621.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145324 : Fin 149155) 885083
    Elkies28.K28Z022.datum621.translatedRoot Elkies28.K28Z022.datum622.translatedRoot Elkies28.K28Z022.datum623.translatedRoot
    Elkies28.K28Z022.datum621.exponent Elkies28.K28Z022.datum622.exponent Elkies28.K28Z022.datum623.exponent
    Elkies28.K28Z022.datum621.root Elkies28.K28Z022.datum622.root Elkies28.K28Z022.datum623.root
    70038 70039 70040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum621 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum621 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum621 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum622 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum622 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum622 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum623 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum623 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum623 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145324) =
      [(70038, 2), (70039, 2), (70040, 2)])

/-- Fully split scalar CSR row 145325, above 885107. -/
theorem row_145325 : ordinaryPi (FullData.A.row (145325 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885107) := ⟨Elkies28.K28Z022.datum626.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145325 : Fin 149155) 885107
    Elkies28.K28Z022.datum626.translatedRoot Elkies28.K28Z022.datum627.translatedRoot Elkies28.K28Z022.datum628.translatedRoot
    Elkies28.K28Z022.datum626.exponent Elkies28.K28Z022.datum627.exponent Elkies28.K28Z022.datum628.exponent
    Elkies28.K28Z022.datum626.root Elkies28.K28Z022.datum627.root Elkies28.K28Z022.datum628.root
    70043 70044 70045
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum626 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum626 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum626 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum627 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum627 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum627 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum628 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum628 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum628 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70045, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145325) =
      [(70043, 2), (70044, 2), (70045, 2)])

/-- Fully split scalar CSR row 145326, above 885127. -/
theorem row_145326 : ordinaryPi (FullData.A.row (145326 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885127) := ⟨Elkies28.K28Z022.datum629.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145326 : Fin 149155) 885127
    Elkies28.K28Z022.datum629.translatedRoot Elkies28.K28Z022.datum630.translatedRoot Elkies28.K28Z022.datum631.translatedRoot
    Elkies28.K28Z022.datum629.exponent Elkies28.K28Z022.datum630.exponent Elkies28.K28Z022.datum631.exponent
    Elkies28.K28Z022.datum629.root Elkies28.K28Z022.datum630.root Elkies28.K28Z022.datum631.root
    70046 70047 70048
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum629 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum629 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum629 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum630 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum630 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum630 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum631 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum631 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum631 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70048, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145326) =
      [(70046, 2), (70047, 2), (70048, 2)])

/-- Fully split scalar CSR row 145327, above 885161. -/
theorem row_145327 : ordinaryPi (FullData.A.row (145327 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885161) := ⟨Elkies28.K28Z022.datum633.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145327 : Fin 149155) 885161
    Elkies28.K28Z022.datum633.translatedRoot Elkies28.K28Z022.datum634.translatedRoot Elkies28.K28Z022.datum635.translatedRoot
    Elkies28.K28Z022.datum633.exponent Elkies28.K28Z022.datum634.exponent Elkies28.K28Z022.datum635.exponent
    Elkies28.K28Z022.datum633.root Elkies28.K28Z022.datum634.root Elkies28.K28Z022.datum635.root
    70050 70051 70052
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum633 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum633 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum633 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum634 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum634 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum634 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum635 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum635 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum635 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70052, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145327) =
      [(70050, 2), (70051, 2), (70052, 2)])

/-- Fully split scalar CSR row 145328, above 885223. -/
theorem row_145328 : ordinaryPi (FullData.A.row (145328 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885223) := ⟨Elkies28.K28Z022.datum638.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145328 : Fin 149155) 885223
    Elkies28.K28Z022.datum638.translatedRoot Elkies28.K28Z022.datum639.translatedRoot Elkies28.K28Z022.datum640.translatedRoot
    Elkies28.K28Z022.datum638.exponent Elkies28.K28Z022.datum639.exponent Elkies28.K28Z022.datum640.exponent
    Elkies28.K28Z022.datum638.root Elkies28.K28Z022.datum639.root Elkies28.K28Z022.datum640.root
    70055 70056 70057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum638 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum638 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum638 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum639 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum639 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum639 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum640 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum640 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum640 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145328) =
      [(70055, 2), (70056, 2), (70057, 2)])

/-- Fully split scalar CSR row 145329, above 885233. -/
theorem row_145329 : ordinaryPi (FullData.A.row (145329 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885233) := ⟨Elkies28.K28Z022.datum641.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145329 : Fin 149155) 885233
    Elkies28.K28Z022.datum641.translatedRoot Elkies28.K28Z022.datum642.translatedRoot Elkies28.K28Z022.datum643.translatedRoot
    Elkies28.K28Z022.datum641.exponent Elkies28.K28Z022.datum642.exponent Elkies28.K28Z022.datum643.exponent
    Elkies28.K28Z022.datum641.root Elkies28.K28Z022.datum642.root Elkies28.K28Z022.datum643.root
    70058 70059 70060
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum641 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum641 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum641 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum642 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum642 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum642 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum643 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum643 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum643 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70060, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145329) =
      [(70058, 2), (70059, 2), (70060, 2)])

/-- Fully split scalar CSR row 145330, above 885239. -/
theorem row_145330 : ordinaryPi (FullData.A.row (145330 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885239) := ⟨Elkies28.K28Z022.datum644.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145330 : Fin 149155) 885239
    Elkies28.K28Z022.datum644.translatedRoot Elkies28.K28Z022.datum645.translatedRoot Elkies28.K28Z022.datum646.translatedRoot
    Elkies28.K28Z022.datum644.exponent Elkies28.K28Z022.datum645.exponent Elkies28.K28Z022.datum646.exponent
    Elkies28.K28Z022.datum644.root Elkies28.K28Z022.datum645.root Elkies28.K28Z022.datum646.root
    70061 70062 70063
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum644 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum644 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum644 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum645 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum645 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum645 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum646 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum646 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum646 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70063, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145330) =
      [(70061, 2), (70062, 2), (70063, 2)])

/-- Fully split scalar CSR row 145331, above 885359. -/
theorem row_145331 : ordinaryPi (FullData.A.row (145331 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885359) := ⟨Elkies28.K28Z022.datum652.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145331 : Fin 149155) 885359
    Elkies28.K28Z022.datum652.translatedRoot Elkies28.K28Z022.datum653.translatedRoot Elkies28.K28Z022.datum654.translatedRoot
    Elkies28.K28Z022.datum652.exponent Elkies28.K28Z022.datum653.exponent Elkies28.K28Z022.datum654.exponent
    Elkies28.K28Z022.datum652.root Elkies28.K28Z022.datum653.root Elkies28.K28Z022.datum654.root
    70069 70070 70071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum652 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum652 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum652 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum653 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum653 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum653 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum654 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum654 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum654 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145331) =
      [(70069, 2), (70070, 2), (70071, 2)])

/-- Fully split scalar CSR row 145332, above 885383. -/
theorem row_145332 : ordinaryPi (FullData.A.row (145332 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885383) := ⟨Elkies28.K28Z022.datum655.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145332 : Fin 149155) 885383
    Elkies28.K28Z022.datum655.translatedRoot Elkies28.K28Z022.datum656.translatedRoot Elkies28.K28Z022.datum657.translatedRoot
    Elkies28.K28Z022.datum655.exponent Elkies28.K28Z022.datum656.exponent Elkies28.K28Z022.datum657.exponent
    Elkies28.K28Z022.datum655.root Elkies28.K28Z022.datum656.root Elkies28.K28Z022.datum657.root
    70072 70073 70074
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum655 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum655 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum655 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum656 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum656 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum656 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum657 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum657 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum657 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70074, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145332) =
      [(70072, 2), (70073, 2), (70074, 2)])

/-- Fully split scalar CSR row 145333, above 885427. -/
theorem row_145333 : ordinaryPi (FullData.A.row (145333 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885427) := ⟨Elkies28.K28Z022.datum661.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145333 : Fin 149155) 885427
    Elkies28.K28Z022.datum661.translatedRoot Elkies28.K28Z022.datum662.translatedRoot Elkies28.K28Z022.datum663.translatedRoot
    Elkies28.K28Z022.datum661.exponent Elkies28.K28Z022.datum662.exponent Elkies28.K28Z022.datum663.exponent
    Elkies28.K28Z022.datum661.root Elkies28.K28Z022.datum662.root Elkies28.K28Z022.datum663.root
    70078 70079 70080
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum661 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum661 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum661 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum662 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum662 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum662 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum663 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum663 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum663 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70080, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145333) =
      [(70078, 2), (70079, 2), (70080, 2)])

/-- Fully split scalar CSR row 145334, above 885487. -/
theorem row_145334 : ordinaryPi (FullData.A.row (145334 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885487) := ⟨Elkies28.K28Z022.datum665.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145334 : Fin 149155) 885487
    Elkies28.K28Z022.datum665.translatedRoot Elkies28.K28Z022.datum666.translatedRoot Elkies28.K28Z022.datum667.translatedRoot
    Elkies28.K28Z022.datum665.exponent Elkies28.K28Z022.datum666.exponent Elkies28.K28Z022.datum667.exponent
    Elkies28.K28Z022.datum665.root Elkies28.K28Z022.datum666.root Elkies28.K28Z022.datum667.root
    70082 70083 70084
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum665 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum665 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum665 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum666 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum666 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum666 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum667 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum667 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum667 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70084, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145334) =
      [(70082, 2), (70083, 2), (70084, 2)])

/-- Fully split scalar CSR row 145335, above 885509. -/
theorem row_145335 : ordinaryPi (FullData.A.row (145335 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885509) := ⟨Elkies28.K28Z022.datum670.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145335 : Fin 149155) 885509
    Elkies28.K28Z022.datum670.translatedRoot Elkies28.K28Z022.datum671.translatedRoot Elkies28.K28Z022.datum672.translatedRoot
    Elkies28.K28Z022.datum670.exponent Elkies28.K28Z022.datum671.exponent Elkies28.K28Z022.datum672.exponent
    Elkies28.K28Z022.datum670.root Elkies28.K28Z022.datum671.root Elkies28.K28Z022.datum672.root
    70087 70088 70089
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum670 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum670 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum670 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum671 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum671 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum671 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum672 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum672 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum672 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70089, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145335) =
      [(70087, 2), (70088, 2), (70089, 2)])

/-- Fully split scalar CSR row 145336, above 885529. -/
theorem row_145336 : ordinaryPi (FullData.A.row (145336 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885529) := ⟨Elkies28.K28Z022.datum674.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145336 : Fin 149155) 885529
    Elkies28.K28Z022.datum674.translatedRoot Elkies28.K28Z022.datum675.translatedRoot Elkies28.K28Z022.datum676.translatedRoot
    Elkies28.K28Z022.datum674.exponent Elkies28.K28Z022.datum675.exponent Elkies28.K28Z022.datum676.exponent
    Elkies28.K28Z022.datum674.root Elkies28.K28Z022.datum675.root Elkies28.K28Z022.datum676.root
    70091 70092 70093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum674 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum674 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum674 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum675 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum675 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum675 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum676 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum676 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum676 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145336) =
      [(70091, 2), (70092, 2), (70093, 2)])

/-- Fully split scalar CSR row 145337, above 885737. -/
theorem row_145337 : ordinaryPi (FullData.A.row (145337 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885737) := ⟨Elkies28.K28Z022.datum682.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145337 : Fin 149155) 885737
    Elkies28.K28Z022.datum682.translatedRoot Elkies28.K28Z022.datum683.translatedRoot Elkies28.K28Z022.datum684.translatedRoot
    Elkies28.K28Z022.datum682.exponent Elkies28.K28Z022.datum683.exponent Elkies28.K28Z022.datum684.exponent
    Elkies28.K28Z022.datum682.root Elkies28.K28Z022.datum683.root Elkies28.K28Z022.datum684.root
    70099 70100 70101
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum682 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum682 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum682 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum683 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum683 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum683 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum684 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum684 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum684 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70101, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145337) =
      [(70099, 2), (70100, 2), (70101, 2)])

/-- Fully split scalar CSR row 145338, above 885793. -/
theorem row_145338 : ordinaryPi (FullData.A.row (145338 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885793) := ⟨Elkies28.K28Z022.datum685.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145338 : Fin 149155) 885793
    Elkies28.K28Z022.datum685.translatedRoot Elkies28.K28Z022.datum686.translatedRoot Elkies28.K28Z022.datum687.translatedRoot
    Elkies28.K28Z022.datum685.exponent Elkies28.K28Z022.datum686.exponent Elkies28.K28Z022.datum687.exponent
    Elkies28.K28Z022.datum685.root Elkies28.K28Z022.datum686.root Elkies28.K28Z022.datum687.root
    70102 70103 70104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum685 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum685 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum685 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum686 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum686 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum686 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum687 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum687 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum687 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145338) =
      [(70102, 2), (70103, 2), (70104, 2)])

/-- Fully split scalar CSR row 145339, above 885803. -/
theorem row_145339 : ordinaryPi (FullData.A.row (145339 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885803) := ⟨Elkies28.K28Z022.datum688.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145339 : Fin 149155) 885803
    Elkies28.K28Z022.datum688.translatedRoot Elkies28.K28Z022.datum689.translatedRoot Elkies28.K28Z022.datum690.translatedRoot
    Elkies28.K28Z022.datum688.exponent Elkies28.K28Z022.datum689.exponent Elkies28.K28Z022.datum690.exponent
    Elkies28.K28Z022.datum688.root Elkies28.K28Z022.datum689.root Elkies28.K28Z022.datum690.root
    70105 70106 70107
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum688 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum688 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum688 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum689 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum689 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum689 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum690 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum690 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum690 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70107, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145339) =
      [(70105, 2), (70106, 2), (70107, 2)])

/-- Fully split scalar CSR row 145340, above 885839. -/
theorem row_145340 : ordinaryPi (FullData.A.row (145340 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885839) := ⟨Elkies28.K28Z022.datum694.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145340 : Fin 149155) 885839
    Elkies28.K28Z022.datum694.translatedRoot Elkies28.K28Z022.datum695.translatedRoot Elkies28.K28Z022.datum696.translatedRoot
    Elkies28.K28Z022.datum694.exponent Elkies28.K28Z022.datum695.exponent Elkies28.K28Z022.datum696.exponent
    Elkies28.K28Z022.datum694.root Elkies28.K28Z022.datum695.root Elkies28.K28Z022.datum696.root
    70111 70112 70113
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum694 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum694 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum694 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum695 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum695 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum695 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum696 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum696 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum696 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70113, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145340) =
      [(70111, 2), (70112, 2), (70113, 2)])

/-- Fully split scalar CSR row 145341, above 885923. -/
theorem row_145341 : ordinaryPi (FullData.A.row (145341 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885923) := ⟨Elkies28.K28Z022.datum701.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145341 : Fin 149155) 885923
    Elkies28.K28Z022.datum701.translatedRoot Elkies28.K28Z022.datum702.translatedRoot Elkies28.K28Z022.datum703.translatedRoot
    Elkies28.K28Z022.datum701.exponent Elkies28.K28Z022.datum702.exponent Elkies28.K28Z022.datum703.exponent
    Elkies28.K28Z022.datum701.root Elkies28.K28Z022.datum702.root Elkies28.K28Z022.datum703.root
    70118 70119 70120
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum701 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum701 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum701 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum702 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum702 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum702 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum703 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum703 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum703 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70120, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145341) =
      [(70118, 2), (70119, 2), (70120, 2)])

/-- Fully split scalar CSR row 145342, above 885931. -/
theorem row_145342 : ordinaryPi (FullData.A.row (145342 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885931) := ⟨Elkies28.K28Z022.datum704.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145342 : Fin 149155) 885931
    Elkies28.K28Z022.datum704.translatedRoot Elkies28.K28Z022.datum705.translatedRoot Elkies28.K28Z022.datum706.translatedRoot
    Elkies28.K28Z022.datum704.exponent Elkies28.K28Z022.datum705.exponent Elkies28.K28Z022.datum706.exponent
    Elkies28.K28Z022.datum704.root Elkies28.K28Z022.datum705.root Elkies28.K28Z022.datum706.root
    70121 70122 70123
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum704 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum704 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum704 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum705 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum705 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum705 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum706 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum706 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum706 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70123, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145342) =
      [(70121, 2), (70122, 2), (70123, 2)])

/-- Fully split scalar CSR row 145343, above 885947. -/
theorem row_145343 : ordinaryPi (FullData.A.row (145343 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 885947) := ⟨Elkies28.K28Z022.datum708.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145343 : Fin 149155) 885947
    Elkies28.K28Z022.datum708.translatedRoot Elkies28.K28Z022.datum709.translatedRoot Elkies28.K28Z022.datum710.translatedRoot
    Elkies28.K28Z022.datum708.exponent Elkies28.K28Z022.datum709.exponent Elkies28.K28Z022.datum710.exponent
    Elkies28.K28Z022.datum708.root Elkies28.K28Z022.datum709.root Elkies28.K28Z022.datum710.root
    70125 70126 70127
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum708 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum708 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum708 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum709 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum709 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum709 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum710 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum710 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum710 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70127, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145343) =
      [(70125, 2), (70126, 2), (70127, 2)])

/-- Fully split scalar CSR row 145344, above 886019. -/
theorem row_145344 : ordinaryPi (FullData.A.row (145344 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 886019) := ⟨Elkies28.K28Z022.datum715.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145344 : Fin 149155) 886019
    Elkies28.K28Z022.datum715.translatedRoot Elkies28.K28Z022.datum716.translatedRoot Elkies28.K28Z022.datum717.translatedRoot
    Elkies28.K28Z022.datum715.exponent Elkies28.K28Z022.datum716.exponent Elkies28.K28Z022.datum717.exponent
    Elkies28.K28Z022.datum715.root Elkies28.K28Z022.datum716.root Elkies28.K28Z022.datum717.root
    70132 70133 70134
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum715 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum715 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum715 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum716 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum716 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum716 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum717 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum717 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum717 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70134, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145344) =
      [(70132, 2), (70133, 2), (70134, 2)])

/-- Fully split scalar CSR row 145345, above 886243. -/
theorem row_145345 : ordinaryPi (FullData.A.row (145345 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 886243) := ⟨Elkies28.K28Z022.datum731.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145345 : Fin 149155) 886243
    Elkies28.K28Z022.datum731.translatedRoot Elkies28.K28Z022.datum732.translatedRoot Elkies28.K28Z022.datum733.translatedRoot
    Elkies28.K28Z022.datum731.exponent Elkies28.K28Z022.datum732.exponent Elkies28.K28Z022.datum733.exponent
    Elkies28.K28Z022.datum731.root Elkies28.K28Z022.datum732.root Elkies28.K28Z022.datum733.root
    70148 70149 70150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum731 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum731 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum731 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum732 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum732 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum732 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum733 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum733 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum733 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145345) =
      [(70148, 2), (70149, 2), (70150, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
