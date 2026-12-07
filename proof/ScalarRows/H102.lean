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
/-- Fully split scalar CSR row 143846, above 768169. -/
theorem row_143846 : ordinaryPi (FullData.A.row (143846 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 768169) := ⟨Elkies28.K28Z013.datum902.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143846 : Fin 149155) 768169
    Elkies28.K28Z013.datum902.translatedRoot Elkies28.K28Z013.datum903.translatedRoot Elkies28.K28Z013.datum904.translatedRoot
    Elkies28.K28Z013.datum902.exponent Elkies28.K28Z013.datum903.exponent Elkies28.K28Z013.datum904.exponent
    Elkies28.K28Z013.datum902.root Elkies28.K28Z013.datum903.root Elkies28.K28Z013.datum904.root
    61319 61320 61321
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum902 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum902 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum902 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum903 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum903 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum903 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum904 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum904 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum904 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61321, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143846) =
      [(61319, 2), (61320, 2), (61321, 2)])

/-- Fully split scalar CSR row 143847, above 768191. -/
theorem row_143847 : ordinaryPi (FullData.A.row (143847 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 768191) := ⟨Elkies28.K28Z013.datum905.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143847 : Fin 149155) 768191
    Elkies28.K28Z013.datum905.translatedRoot Elkies28.K28Z013.datum906.translatedRoot Elkies28.K28Z013.datum907.translatedRoot
    Elkies28.K28Z013.datum905.exponent Elkies28.K28Z013.datum906.exponent Elkies28.K28Z013.datum907.exponent
    Elkies28.K28Z013.datum905.root Elkies28.K28Z013.datum906.root Elkies28.K28Z013.datum907.root
    61322 61323 61324
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum905 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum905 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum905 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum906 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum906 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum906 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum907 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum907 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum907 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61324, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143847) =
      [(61322, 2), (61323, 2), (61324, 2)])

/-- Fully split scalar CSR row 143848, above 768193. -/
theorem row_143848 : ordinaryPi (FullData.A.row (143848 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 768193) := ⟨Elkies28.K28Z013.datum908.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143848 : Fin 149155) 768193
    Elkies28.K28Z013.datum908.translatedRoot Elkies28.K28Z013.datum909.translatedRoot Elkies28.K28Z013.datum910.translatedRoot
    Elkies28.K28Z013.datum908.exponent Elkies28.K28Z013.datum909.exponent Elkies28.K28Z013.datum910.exponent
    Elkies28.K28Z013.datum908.root Elkies28.K28Z013.datum909.root Elkies28.K28Z013.datum910.root
    61325 61326 61327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum908 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum908 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum908 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum909 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum909 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum909 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum910 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum910 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum910 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143848) =
      [(61325, 2), (61326, 2), (61327, 2)])

/-- Fully split scalar CSR row 143849, above 768329. -/
theorem row_143849 : ordinaryPi (FullData.A.row (143849 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 768329) := ⟨Elkies28.K28Z013.datum918.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143849 : Fin 149155) 768329
    Elkies28.K28Z013.datum918.translatedRoot Elkies28.K28Z013.datum919.translatedRoot Elkies28.K28Z013.datum920.translatedRoot
    Elkies28.K28Z013.datum918.exponent Elkies28.K28Z013.datum919.exponent Elkies28.K28Z013.datum920.exponent
    Elkies28.K28Z013.datum918.root Elkies28.K28Z013.datum919.root Elkies28.K28Z013.datum920.root
    61335 61336 61337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum918 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum918 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum918 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum919 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum919 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum919 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum920 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum920 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum920 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143849) =
      [(61335, 2), (61336, 2), (61337, 2)])

/-- Fully split scalar CSR row 143850, above 768359. -/
theorem row_143850 : ordinaryPi (FullData.A.row (143850 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 768359) := ⟨Elkies28.K28Z013.datum923.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143850 : Fin 149155) 768359
    Elkies28.K28Z013.datum923.translatedRoot Elkies28.K28Z013.datum924.translatedRoot Elkies28.K28Z013.datum925.translatedRoot
    Elkies28.K28Z013.datum923.exponent Elkies28.K28Z013.datum924.exponent Elkies28.K28Z013.datum925.exponent
    Elkies28.K28Z013.datum923.root Elkies28.K28Z013.datum924.root Elkies28.K28Z013.datum925.root
    61340 61341 61342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum923 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum923 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum923 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum924 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum924 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum924 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum925 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum925 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum925 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143850) =
      [(61340, 2), (61341, 2), (61342, 2)])

/-- Fully split scalar CSR row 143851, above 768401. -/
theorem row_143851 : ordinaryPi (FullData.A.row (143851 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 768401) := ⟨Elkies28.K28Z013.datum928.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143851 : Fin 149155) 768401
    Elkies28.K28Z013.datum928.translatedRoot Elkies28.K28Z013.datum929.translatedRoot Elkies28.K28Z013.datum930.translatedRoot
    Elkies28.K28Z013.datum928.exponent Elkies28.K28Z013.datum929.exponent Elkies28.K28Z013.datum930.exponent
    Elkies28.K28Z013.datum928.root Elkies28.K28Z013.datum929.root Elkies28.K28Z013.datum930.root
    61345 61346 61347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum928 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum928 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum928 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum929 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum929 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum929 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum930 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum930 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum930 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143851) =
      [(61345, 2), (61346, 2), (61347, 2)])

/-- Fully split scalar CSR row 143852, above 768431. -/
theorem row_143852 : ordinaryPi (FullData.A.row (143852 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 768431) := ⟨Elkies28.K28Z013.datum932.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143852 : Fin 149155) 768431
    Elkies28.K28Z013.datum932.translatedRoot Elkies28.K28Z013.datum933.translatedRoot Elkies28.K28Z013.datum934.translatedRoot
    Elkies28.K28Z013.datum932.exponent Elkies28.K28Z013.datum933.exponent Elkies28.K28Z013.datum934.exponent
    Elkies28.K28Z013.datum932.root Elkies28.K28Z013.datum933.root Elkies28.K28Z013.datum934.root
    61349 61350 61351
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum932 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum932 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum932 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum933 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum933 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum933 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum934 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum934 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum934 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61351, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143852) =
      [(61349, 2), (61350, 2), (61351, 2)])

/-- Fully split scalar CSR row 143853, above 768787. -/
theorem row_143853 : ordinaryPi (FullData.A.row (143853 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 768787) := ⟨Elkies28.K28Z013.datum946.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143853 : Fin 149155) 768787
    Elkies28.K28Z013.datum946.translatedRoot Elkies28.K28Z013.datum947.translatedRoot Elkies28.K28Z013.datum948.translatedRoot
    Elkies28.K28Z013.datum946.exponent Elkies28.K28Z013.datum947.exponent Elkies28.K28Z013.datum948.exponent
    Elkies28.K28Z013.datum946.root Elkies28.K28Z013.datum947.root Elkies28.K28Z013.datum948.root
    61363 61364 61365
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum946 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum946 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum946 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum947 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum947 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum947 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum948 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum948 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum948 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61365, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143853) =
      [(61363, 2), (61364, 2), (61365, 2)])

/-- Fully split scalar CSR row 143854, above 768853. -/
theorem row_143854 : ordinaryPi (FullData.A.row (143854 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 768853) := ⟨Elkies28.K28Z013.datum953.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143854 : Fin 149155) 768853
    Elkies28.K28Z013.datum953.translatedRoot Elkies28.K28Z013.datum954.translatedRoot Elkies28.K28Z013.datum955.translatedRoot
    Elkies28.K28Z013.datum953.exponent Elkies28.K28Z013.datum954.exponent Elkies28.K28Z013.datum955.exponent
    Elkies28.K28Z013.datum953.root Elkies28.K28Z013.datum954.root Elkies28.K28Z013.datum955.root
    61370 61371 61372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum953 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum953 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum953 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum954 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum954 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum954 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum955 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum955 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum955 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143854) =
      [(61370, 2), (61371, 2), (61372, 2)])

/-- Fully split scalar CSR row 143855, above 768983. -/
theorem row_143855 : ordinaryPi (FullData.A.row (143855 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 768983) := ⟨Elkies28.K28Z013.datum961.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143855 : Fin 149155) 768983
    Elkies28.K28Z013.datum961.translatedRoot Elkies28.K28Z013.datum962.translatedRoot Elkies28.K28Z013.datum963.translatedRoot
    Elkies28.K28Z013.datum961.exponent Elkies28.K28Z013.datum962.exponent Elkies28.K28Z013.datum963.exponent
    Elkies28.K28Z013.datum961.root Elkies28.K28Z013.datum962.root Elkies28.K28Z013.datum963.root
    61378 61379 61380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum961 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum961 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum961 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum962 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum962 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum962 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum963 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum963 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum963 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143855) =
      [(61378, 2), (61379, 2), (61380, 2)])

/-- Fully split scalar CSR row 143856, above 769003. -/
theorem row_143856 : ordinaryPi (FullData.A.row (143856 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769003) := ⟨Elkies28.K28Z013.datum964.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143856 : Fin 149155) 769003
    Elkies28.K28Z013.datum964.translatedRoot Elkies28.K28Z013.datum965.translatedRoot Elkies28.K28Z013.datum966.translatedRoot
    Elkies28.K28Z013.datum964.exponent Elkies28.K28Z013.datum965.exponent Elkies28.K28Z013.datum966.exponent
    Elkies28.K28Z013.datum964.root Elkies28.K28Z013.datum965.root Elkies28.K28Z013.datum966.root
    61381 61382 61383
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum964 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum964 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum964 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum965 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum965 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum965 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum966 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum966 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum966 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61383, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143856) =
      [(61381, 2), (61382, 2), (61383, 2)])

/-- Fully split scalar CSR row 143857, above 769123. -/
theorem row_143857 : ordinaryPi (FullData.A.row (143857 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769123) := ⟨Elkies28.K28Z013.datum975.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143857 : Fin 149155) 769123
    Elkies28.K28Z013.datum975.translatedRoot Elkies28.K28Z013.datum976.translatedRoot Elkies28.K28Z013.datum977.translatedRoot
    Elkies28.K28Z013.datum975.exponent Elkies28.K28Z013.datum976.exponent Elkies28.K28Z013.datum977.exponent
    Elkies28.K28Z013.datum975.root Elkies28.K28Z013.datum976.root Elkies28.K28Z013.datum977.root
    61392 61393 61394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum975 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum975 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum975 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum976 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum976 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum976 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum977 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum977 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum977 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143857) =
      [(61392, 2), (61393, 2), (61394, 2)])

/-- Fully split scalar CSR row 143858, above 769207. -/
theorem row_143858 : ordinaryPi (FullData.A.row (143858 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769207) := ⟨Elkies28.K28Z013.datum981.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143858 : Fin 149155) 769207
    Elkies28.K28Z013.datum981.translatedRoot Elkies28.K28Z013.datum982.translatedRoot Elkies28.K28Z013.datum983.translatedRoot
    Elkies28.K28Z013.datum981.exponent Elkies28.K28Z013.datum982.exponent Elkies28.K28Z013.datum983.exponent
    Elkies28.K28Z013.datum981.root Elkies28.K28Z013.datum982.root Elkies28.K28Z013.datum983.root
    61398 61399 61400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum981 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum981 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum981 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum982 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum982 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum982 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum983 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum983 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum983 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143858) =
      [(61398, 2), (61399, 2), (61400, 2)])

/-- Fully split scalar CSR row 143859, above 769259. -/
theorem row_143859 : ordinaryPi (FullData.A.row (143859 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769259) := ⟨Elkies28.K28Z013.datum986.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143859 : Fin 149155) 769259
    Elkies28.K28Z013.datum986.translatedRoot Elkies28.K28Z013.datum987.translatedRoot Elkies28.K28Z013.datum988.translatedRoot
    Elkies28.K28Z013.datum986.exponent Elkies28.K28Z013.datum987.exponent Elkies28.K28Z013.datum988.exponent
    Elkies28.K28Z013.datum986.root Elkies28.K28Z013.datum987.root Elkies28.K28Z013.datum988.root
    61403 61404 61405
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum986 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum986 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum986 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum987 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum987 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum987 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum988 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum988 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum988 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61405, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143859) =
      [(61403, 2), (61404, 2), (61405, 2)])

/-- Fully split scalar CSR row 143860, above 769297. -/
theorem row_143860 : ordinaryPi (FullData.A.row (143860 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769297) := ⟨Elkies28.K28Z013.datum990.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143860 : Fin 149155) 769297
    Elkies28.K28Z013.datum990.translatedRoot Elkies28.K28Z013.datum991.translatedRoot Elkies28.K28Z013.datum992.translatedRoot
    Elkies28.K28Z013.datum990.exponent Elkies28.K28Z013.datum991.exponent Elkies28.K28Z013.datum992.exponent
    Elkies28.K28Z013.datum990.root Elkies28.K28Z013.datum991.root Elkies28.K28Z013.datum992.root
    61407 61408 61409
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum990 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum990 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum990 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum991 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum991 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum991 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum992 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum992 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum992 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61409, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143860) =
      [(61407, 2), (61408, 2), (61409, 2)])

/-- Fully split scalar CSR row 143861, above 769309. -/
theorem row_143861 : ordinaryPi (FullData.A.row (143861 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769309) := ⟨Elkies28.K28Z013.datum993.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143861 : Fin 149155) 769309
    Elkies28.K28Z013.datum993.translatedRoot Elkies28.K28Z013.datum994.translatedRoot Elkies28.K28Z013.datum995.translatedRoot
    Elkies28.K28Z013.datum993.exponent Elkies28.K28Z013.datum994.exponent Elkies28.K28Z013.datum995.exponent
    Elkies28.K28Z013.datum993.root Elkies28.K28Z013.datum994.root Elkies28.K28Z013.datum995.root
    61410 61411 61412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum993 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum993 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum993 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum994 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum994 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum994 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum995 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum995 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum995 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143861) =
      [(61410, 2), (61411, 2), (61412, 2)])

/-- Fully split scalar CSR row 143862, above 769357. -/
theorem row_143862 : ordinaryPi (FullData.A.row (143862 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769357) := ⟨Elkies28.K28Z013.datum997.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143862 : Fin 149155) 769357
    Elkies28.K28Z013.datum997.translatedRoot Elkies28.K28Z013.datum998.translatedRoot Elkies28.K28Z013.datum999.translatedRoot
    Elkies28.K28Z013.datum997.exponent Elkies28.K28Z013.datum998.exponent Elkies28.K28Z013.datum999.exponent
    Elkies28.K28Z013.datum997.root Elkies28.K28Z013.datum998.root Elkies28.K28Z013.datum999.root
    61414 61415 61416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum997 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum997 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum997 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum998 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum998 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum998 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum999 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum999 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum999 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143862) =
      [(61414, 2), (61415, 2), (61416, 2)])

/-- Fully split scalar CSR row 143863, above 769429. -/
theorem row_143863 : ordinaryPi (FullData.A.row (143863 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769429) := ⟨Elkies28.K28Z014.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143863 : Fin 149155) 769429
    Elkies28.K28Z014.datum002.translatedRoot Elkies28.K28Z014.datum003.translatedRoot Elkies28.K28Z014.datum004.translatedRoot
    Elkies28.K28Z014.datum002.exponent Elkies28.K28Z014.datum003.exponent Elkies28.K28Z014.datum004.exponent
    Elkies28.K28Z014.datum002.root Elkies28.K28Z014.datum003.root Elkies28.K28Z014.datum004.root
    61419 61420 61421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum002 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum002 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum002 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum003 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum003 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum003 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum004 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum004 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum004 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143863) =
      [(61419, 2), (61420, 2), (61421, 2)])

/-- Fully split scalar CSR row 143864, above 769463. -/
theorem row_143864 : ordinaryPi (FullData.A.row (143864 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769463) := ⟨Elkies28.K28Z014.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143864 : Fin 149155) 769463
    Elkies28.K28Z014.datum007.translatedRoot Elkies28.K28Z014.datum008.translatedRoot Elkies28.K28Z014.datum009.translatedRoot
    Elkies28.K28Z014.datum007.exponent Elkies28.K28Z014.datum008.exponent Elkies28.K28Z014.datum009.exponent
    Elkies28.K28Z014.datum007.root Elkies28.K28Z014.datum008.root Elkies28.K28Z014.datum009.root
    61424 61425 61426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum007 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum007 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum007 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum008 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum008 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum008 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum009 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum009 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum009 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143864) =
      [(61424, 2), (61425, 2), (61426, 2)])

/-- Fully split scalar CSR row 143865, above 769469. -/
theorem row_143865 : ordinaryPi (FullData.A.row (143865 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769469) := ⟨Elkies28.K28Z014.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143865 : Fin 149155) 769469
    Elkies28.K28Z014.datum010.translatedRoot Elkies28.K28Z014.datum011.translatedRoot Elkies28.K28Z014.datum012.translatedRoot
    Elkies28.K28Z014.datum010.exponent Elkies28.K28Z014.datum011.exponent Elkies28.K28Z014.datum012.exponent
    Elkies28.K28Z014.datum010.root Elkies28.K28Z014.datum011.root Elkies28.K28Z014.datum012.root
    61427 61428 61429
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum010 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum010 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum010 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum011 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum011 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum011 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum012 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum012 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum012 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61429, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143865) =
      [(61427, 2), (61428, 2), (61429, 2)])

/-- Fully split scalar CSR row 143866, above 769589. -/
theorem row_143866 : ordinaryPi (FullData.A.row (143866 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769589) := ⟨Elkies28.K28Z014.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143866 : Fin 149155) 769589
    Elkies28.K28Z014.datum018.translatedRoot Elkies28.K28Z014.datum019.translatedRoot Elkies28.K28Z014.datum020.translatedRoot
    Elkies28.K28Z014.datum018.exponent Elkies28.K28Z014.datum019.exponent Elkies28.K28Z014.datum020.exponent
    Elkies28.K28Z014.datum018.root Elkies28.K28Z014.datum019.root Elkies28.K28Z014.datum020.root
    61435 61436 61437
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum018 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum018 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum018 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum019 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum019 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum019 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum020 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum020 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum020 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61437, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143866) =
      [(61435, 2), (61436, 2), (61437, 2)])

/-- Fully split scalar CSR row 143867, above 769597. -/
theorem row_143867 : ordinaryPi (FullData.A.row (143867 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769597) := ⟨Elkies28.K28Z014.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143867 : Fin 149155) 769597
    Elkies28.K28Z014.datum022.translatedRoot Elkies28.K28Z014.datum023.translatedRoot Elkies28.K28Z014.datum024.translatedRoot
    Elkies28.K28Z014.datum022.exponent Elkies28.K28Z014.datum023.exponent Elkies28.K28Z014.datum024.exponent
    Elkies28.K28Z014.datum022.root Elkies28.K28Z014.datum023.root Elkies28.K28Z014.datum024.root
    61439 61440 61441
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum022 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum022 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum022 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum023 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum023 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum023 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum024 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum024 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum024 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61441, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143867) =
      [(61439, 2), (61440, 2), (61441, 2)])

/-- Fully split scalar CSR row 143868, above 769627. -/
theorem row_143868 : ordinaryPi (FullData.A.row (143868 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769627) := ⟨Elkies28.K28Z014.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143868 : Fin 149155) 769627
    Elkies28.K28Z014.datum026.translatedRoot Elkies28.K28Z014.datum027.translatedRoot Elkies28.K28Z014.datum028.translatedRoot
    Elkies28.K28Z014.datum026.exponent Elkies28.K28Z014.datum027.exponent Elkies28.K28Z014.datum028.exponent
    Elkies28.K28Z014.datum026.root Elkies28.K28Z014.datum027.root Elkies28.K28Z014.datum028.root
    61443 61444 61445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum026 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum026 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum026 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum027 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum027 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum027 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum028 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum028 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum028 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143868) =
      [(61443, 2), (61444, 2), (61445, 2)])

/-- Fully split scalar CSR row 143869, above 769673. -/
theorem row_143869 : ordinaryPi (FullData.A.row (143869 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769673) := ⟨Elkies28.K28Z014.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143869 : Fin 149155) 769673
    Elkies28.K28Z014.datum031.translatedRoot Elkies28.K28Z014.datum032.translatedRoot Elkies28.K28Z014.datum033.translatedRoot
    Elkies28.K28Z014.datum031.exponent Elkies28.K28Z014.datum032.exponent Elkies28.K28Z014.datum033.exponent
    Elkies28.K28Z014.datum031.root Elkies28.K28Z014.datum032.root Elkies28.K28Z014.datum033.root
    61448 61449 61450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum031 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum031 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum031 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum032 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum032 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum032 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum033 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum033 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum033 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143869) =
      [(61448, 2), (61449, 2), (61450, 2)])

/-- Fully split scalar CSR row 143870, above 769729. -/
theorem row_143870 : ordinaryPi (FullData.A.row (143870 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769729) := ⟨Elkies28.K28Z014.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143870 : Fin 149155) 769729
    Elkies28.K28Z014.datum035.translatedRoot Elkies28.K28Z014.datum036.translatedRoot Elkies28.K28Z014.datum037.translatedRoot
    Elkies28.K28Z014.datum035.exponent Elkies28.K28Z014.datum036.exponent Elkies28.K28Z014.datum037.exponent
    Elkies28.K28Z014.datum035.root Elkies28.K28Z014.datum036.root Elkies28.K28Z014.datum037.root
    61452 61453 61454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum035 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum035 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum035 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum036 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum036 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum036 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum037 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum037 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum037 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143870) =
      [(61452, 2), (61453, 2), (61454, 2)])

/-- Fully split scalar CSR row 143871, above 769837. -/
theorem row_143871 : ordinaryPi (FullData.A.row (143871 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769837) := ⟨Elkies28.K28Z014.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143871 : Fin 149155) 769837
    Elkies28.K28Z014.datum043.translatedRoot Elkies28.K28Z014.datum044.translatedRoot Elkies28.K28Z014.datum045.translatedRoot
    Elkies28.K28Z014.datum043.exponent Elkies28.K28Z014.datum044.exponent Elkies28.K28Z014.datum045.exponent
    Elkies28.K28Z014.datum043.root Elkies28.K28Z014.datum044.root Elkies28.K28Z014.datum045.root
    61460 61461 61462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum043 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum043 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum043 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum044 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum044 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum044 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum045 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum045 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum045 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143871) =
      [(61460, 2), (61461, 2), (61462, 2)])

/-- Fully split scalar CSR row 143872, above 769871. -/
theorem row_143872 : ordinaryPi (FullData.A.row (143872 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769871) := ⟨Elkies28.K28Z014.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143872 : Fin 149155) 769871
    Elkies28.K28Z014.datum046.translatedRoot Elkies28.K28Z014.datum047.translatedRoot Elkies28.K28Z014.datum048.translatedRoot
    Elkies28.K28Z014.datum046.exponent Elkies28.K28Z014.datum047.exponent Elkies28.K28Z014.datum048.exponent
    Elkies28.K28Z014.datum046.root Elkies28.K28Z014.datum047.root Elkies28.K28Z014.datum048.root
    61463 61464 61465
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum046 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum046 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum046 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum047 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum047 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum047 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum048 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum048 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum048 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61465, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143872) =
      [(61463, 2), (61464, 2), (61465, 2)])

/-- Fully split scalar CSR row 143873, above 769997. -/
theorem row_143873 : ordinaryPi (FullData.A.row (143873 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769997) := ⟨Elkies28.K28Z014.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143873 : Fin 149155) 769997
    Elkies28.K28Z014.datum055.translatedRoot Elkies28.K28Z014.datum056.translatedRoot Elkies28.K28Z014.datum057.translatedRoot
    Elkies28.K28Z014.datum055.exponent Elkies28.K28Z014.datum056.exponent Elkies28.K28Z014.datum057.exponent
    Elkies28.K28Z014.datum055.root Elkies28.K28Z014.datum056.root Elkies28.K28Z014.datum057.root
    61472 61473 61474
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum055 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum055 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum055 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum056 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum056 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum056 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum057 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum057 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum057 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61474, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143873) =
      [(61472, 2), (61473, 2), (61474, 2)])

/-- Fully split scalar CSR row 143874, above 770027. -/
theorem row_143874 : ordinaryPi (FullData.A.row (143874 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 770027) := ⟨Elkies28.K28Z014.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143874 : Fin 149155) 770027
    Elkies28.K28Z014.datum059.translatedRoot Elkies28.K28Z014.datum060.translatedRoot Elkies28.K28Z014.datum061.translatedRoot
    Elkies28.K28Z014.datum059.exponent Elkies28.K28Z014.datum060.exponent Elkies28.K28Z014.datum061.exponent
    Elkies28.K28Z014.datum059.root Elkies28.K28Z014.datum060.root Elkies28.K28Z014.datum061.root
    61476 61477 61478
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum059 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum059 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum059 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum060 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum060 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum060 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum061 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum061 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum061 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61478, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143874) =
      [(61476, 2), (61477, 2), (61478, 2)])

/-- Fully split scalar CSR row 143875, above 770111. -/
theorem row_143875 : ordinaryPi (FullData.A.row (143875 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 770111) := ⟨Elkies28.K28Z014.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143875 : Fin 149155) 770111
    Elkies28.K28Z014.datum067.translatedRoot Elkies28.K28Z014.datum068.translatedRoot Elkies28.K28Z014.datum069.translatedRoot
    Elkies28.K28Z014.datum067.exponent Elkies28.K28Z014.datum068.exponent Elkies28.K28Z014.datum069.exponent
    Elkies28.K28Z014.datum067.root Elkies28.K28Z014.datum068.root Elkies28.K28Z014.datum069.root
    61484 61485 61486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum067 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum067 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum067 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum068 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum068 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum068 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum069 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum069 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum069 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143875) =
      [(61484, 2), (61485, 2), (61486, 2)])

/-- Fully split scalar CSR row 143876, above 770177. -/
theorem row_143876 : ordinaryPi (FullData.A.row (143876 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 770177) := ⟨Elkies28.K28Z014.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143876 : Fin 149155) 770177
    Elkies28.K28Z014.datum074.translatedRoot Elkies28.K28Z014.datum075.translatedRoot Elkies28.K28Z014.datum076.translatedRoot
    Elkies28.K28Z014.datum074.exponent Elkies28.K28Z014.datum075.exponent Elkies28.K28Z014.datum076.exponent
    Elkies28.K28Z014.datum074.root Elkies28.K28Z014.datum075.root Elkies28.K28Z014.datum076.root
    61491 61492 61493
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum074 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum074 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum074 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum075 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum075 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum075 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum076 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum076 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum076 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61493, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143876) =
      [(61491, 2), (61492, 2), (61493, 2)])

/-- Fully split scalar CSR row 143877, above 770191. -/
theorem row_143877 : ordinaryPi (FullData.A.row (143877 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 770191) := ⟨Elkies28.K28Z014.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143877 : Fin 149155) 770191
    Elkies28.K28Z014.datum079.translatedRoot Elkies28.K28Z014.datum080.translatedRoot Elkies28.K28Z014.datum081.translatedRoot
    Elkies28.K28Z014.datum079.exponent Elkies28.K28Z014.datum080.exponent Elkies28.K28Z014.datum081.exponent
    Elkies28.K28Z014.datum079.root Elkies28.K28Z014.datum080.root Elkies28.K28Z014.datum081.root
    61496 61497 61498
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum079 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum079 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum079 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum080 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum080 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum080 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum081 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum081 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum081 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61498, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143877) =
      [(61496, 2), (61497, 2), (61498, 2)])

/-- Fully split scalar CSR row 143878, above 770239. -/
theorem row_143878 : ordinaryPi (FullData.A.row (143878 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 770239) := ⟨Elkies28.K28Z014.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143878 : Fin 149155) 770239
    Elkies28.K28Z014.datum084.translatedRoot Elkies28.K28Z014.datum085.translatedRoot Elkies28.K28Z014.datum086.translatedRoot
    Elkies28.K28Z014.datum084.exponent Elkies28.K28Z014.datum085.exponent Elkies28.K28Z014.datum086.exponent
    Elkies28.K28Z014.datum084.root Elkies28.K28Z014.datum085.root Elkies28.K28Z014.datum086.root
    61501 61502 61503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum084 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum084 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum084 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum085 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum085 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum085 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum086 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum086 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum086 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143878) =
      [(61501, 2), (61502, 2), (61503, 2)])

/-- Fully split scalar CSR row 143879, above 770291. -/
theorem row_143879 : ordinaryPi (FullData.A.row (143879 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 770291) := ⟨Elkies28.K28Z014.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143879 : Fin 149155) 770291
    Elkies28.K28Z014.datum088.translatedRoot Elkies28.K28Z014.datum089.translatedRoot Elkies28.K28Z014.datum090.translatedRoot
    Elkies28.K28Z014.datum088.exponent Elkies28.K28Z014.datum089.exponent Elkies28.K28Z014.datum090.exponent
    Elkies28.K28Z014.datum088.root Elkies28.K28Z014.datum089.root Elkies28.K28Z014.datum090.root
    61505 61506 61507
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum088 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum088 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum088 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum089 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum089 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum089 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum090 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum090 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum090 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61507, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143879) =
      [(61505, 2), (61506, 2), (61507, 2)])

/-- Fully split scalar CSR row 143880, above 770359. -/
theorem row_143880 : ordinaryPi (FullData.A.row (143880 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 770359) := ⟨Elkies28.K28Z014.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143880 : Fin 149155) 770359
    Elkies28.K28Z014.datum093.translatedRoot Elkies28.K28Z014.datum094.translatedRoot Elkies28.K28Z014.datum095.translatedRoot
    Elkies28.K28Z014.datum093.exponent Elkies28.K28Z014.datum094.exponent Elkies28.K28Z014.datum095.exponent
    Elkies28.K28Z014.datum093.root Elkies28.K28Z014.datum094.root Elkies28.K28Z014.datum095.root
    61510 61511 61512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum093 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum093 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum093 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum094 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum094 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum094 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum095 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum095 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum095 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143880) =
      [(61510, 2), (61511, 2), (61512, 2)])

/-- Fully split scalar CSR row 143881, above 770387. -/
theorem row_143881 : ordinaryPi (FullData.A.row (143881 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 770387) := ⟨Elkies28.K28Z014.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143881 : Fin 149155) 770387
    Elkies28.K28Z014.datum096.translatedRoot Elkies28.K28Z014.datum097.translatedRoot Elkies28.K28Z014.datum098.translatedRoot
    Elkies28.K28Z014.datum096.exponent Elkies28.K28Z014.datum097.exponent Elkies28.K28Z014.datum098.exponent
    Elkies28.K28Z014.datum096.root Elkies28.K28Z014.datum097.root Elkies28.K28Z014.datum098.root
    61513 61514 61515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum096 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum096 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum096 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum097 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum097 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum097 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum098 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum098 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum098 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143881) =
      [(61513, 2), (61514, 2), (61515, 2)])

/-- Fully split scalar CSR row 143882, above 770447. -/
theorem row_143882 : ordinaryPi (FullData.A.row (143882 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 770447) := ⟨Elkies28.K28Z014.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143882 : Fin 149155) 770447
    Elkies28.K28Z014.datum102.translatedRoot Elkies28.K28Z014.datum103.translatedRoot Elkies28.K28Z014.datum104.translatedRoot
    Elkies28.K28Z014.datum102.exponent Elkies28.K28Z014.datum103.exponent Elkies28.K28Z014.datum104.exponent
    Elkies28.K28Z014.datum102.root Elkies28.K28Z014.datum103.root Elkies28.K28Z014.datum104.root
    61519 61520 61521
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum102 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum102 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum102 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum103 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum103 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum103 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum104 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum104 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum104 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61521, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143882) =
      [(61519, 2), (61520, 2), (61521, 2)])

/-- Fully split scalar CSR row 143883, above 770503. -/
theorem row_143883 : ordinaryPi (FullData.A.row (143883 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 770503) := ⟨Elkies28.K28Z014.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143883 : Fin 149155) 770503
    Elkies28.K28Z014.datum107.translatedRoot Elkies28.K28Z014.datum108.translatedRoot Elkies28.K28Z014.datum109.translatedRoot
    Elkies28.K28Z014.datum107.exponent Elkies28.K28Z014.datum108.exponent Elkies28.K28Z014.datum109.exponent
    Elkies28.K28Z014.datum107.root Elkies28.K28Z014.datum108.root Elkies28.K28Z014.datum109.root
    61524 61525 61526
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum107 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum107 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum107 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum108 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum108 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum108 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum109 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum109 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum109 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61526, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143883) =
      [(61524, 2), (61525, 2), (61526, 2)])

/-- Fully split scalar CSR row 143884, above 770557. -/
theorem row_143884 : ordinaryPi (FullData.A.row (143884 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 770557) := ⟨Elkies28.K28Z014.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143884 : Fin 149155) 770557
    Elkies28.K28Z014.datum112.translatedRoot Elkies28.K28Z014.datum113.translatedRoot Elkies28.K28Z014.datum114.translatedRoot
    Elkies28.K28Z014.datum112.exponent Elkies28.K28Z014.datum113.exponent Elkies28.K28Z014.datum114.exponent
    Elkies28.K28Z014.datum112.root Elkies28.K28Z014.datum113.root Elkies28.K28Z014.datum114.root
    61529 61530 61531
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum112 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum112 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum112 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum113 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum113 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum113 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum114 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum114 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum114 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61531, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143884) =
      [(61529, 2), (61530, 2), (61531, 2)])

/-- Fully split scalar CSR row 143885, above 770579. -/
theorem row_143885 : ordinaryPi (FullData.A.row (143885 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 770579) := ⟨Elkies28.K28Z014.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143885 : Fin 149155) 770579
    Elkies28.K28Z014.datum115.translatedRoot Elkies28.K28Z014.datum116.translatedRoot Elkies28.K28Z014.datum117.translatedRoot
    Elkies28.K28Z014.datum115.exponent Elkies28.K28Z014.datum116.exponent Elkies28.K28Z014.datum117.exponent
    Elkies28.K28Z014.datum115.root Elkies28.K28Z014.datum116.root Elkies28.K28Z014.datum117.root
    61532 61533 61534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum115 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum115 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum115 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum116 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum116 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum116 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum117 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum117 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum117 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143885) =
      [(61532, 2), (61533, 2), (61534, 2)])

/-- Fully split scalar CSR row 143886, above 770591. -/
theorem row_143886 : ordinaryPi (FullData.A.row (143886 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 770591) := ⟨Elkies28.K28Z014.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143886 : Fin 149155) 770591
    Elkies28.K28Z014.datum119.translatedRoot Elkies28.K28Z014.datum120.translatedRoot Elkies28.K28Z014.datum121.translatedRoot
    Elkies28.K28Z014.datum119.exponent Elkies28.K28Z014.datum120.exponent Elkies28.K28Z014.datum121.exponent
    Elkies28.K28Z014.datum119.root Elkies28.K28Z014.datum120.root Elkies28.K28Z014.datum121.root
    61536 61537 61538
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum119 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum119 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum119 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum120 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum120 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum120 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum121 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum121 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum121 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61538, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143886) =
      [(61536, 2), (61537, 2), (61538, 2)])

/-- Fully split scalar CSR row 143887, above 770867. -/
theorem row_143887 : ordinaryPi (FullData.A.row (143887 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 770867) := ⟨Elkies28.K28Z014.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143887 : Fin 149155) 770867
    Elkies28.K28Z014.datum134.translatedRoot Elkies28.K28Z014.datum135.translatedRoot Elkies28.K28Z014.datum136.translatedRoot
    Elkies28.K28Z014.datum134.exponent Elkies28.K28Z014.datum135.exponent Elkies28.K28Z014.datum136.exponent
    Elkies28.K28Z014.datum134.root Elkies28.K28Z014.datum135.root Elkies28.K28Z014.datum136.root
    61551 61552 61553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum134 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum134 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum134 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum135 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum135 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum135 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum136 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum136 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum136 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143887) =
      [(61551, 2), (61552, 2), (61553, 2)])

/-- Fully split scalar CSR row 143888, above 771233. -/
theorem row_143888 : ordinaryPi (FullData.A.row (143888 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 771233) := ⟨Elkies28.K28Z014.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143888 : Fin 149155) 771233
    Elkies28.K28Z014.datum154.translatedRoot Elkies28.K28Z014.datum155.translatedRoot Elkies28.K28Z014.datum156.translatedRoot
    Elkies28.K28Z014.datum154.exponent Elkies28.K28Z014.datum155.exponent Elkies28.K28Z014.datum156.exponent
    Elkies28.K28Z014.datum154.root Elkies28.K28Z014.datum155.root Elkies28.K28Z014.datum156.root
    61571 61572 61573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum154 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum154 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum154 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum155 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum155 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum155 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum156 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum156 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum156 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143888) =
      [(61571, 2), (61572, 2), (61573, 2)])

/-- Fully split scalar CSR row 143889, above 771269. -/
theorem row_143889 : ordinaryPi (FullData.A.row (143889 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 771269) := ⟨Elkies28.K28Z014.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143889 : Fin 149155) 771269
    Elkies28.K28Z014.datum157.translatedRoot Elkies28.K28Z014.datum158.translatedRoot Elkies28.K28Z014.datum159.translatedRoot
    Elkies28.K28Z014.datum157.exponent Elkies28.K28Z014.datum158.exponent Elkies28.K28Z014.datum159.exponent
    Elkies28.K28Z014.datum157.root Elkies28.K28Z014.datum158.root Elkies28.K28Z014.datum159.root
    61574 61575 61576
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum157 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum157 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum157 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum158 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum158 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum158 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum159 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum159 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum159 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61576, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143889) =
      [(61574, 2), (61575, 2), (61576, 2)])

/-- Fully split scalar CSR row 143890, above 771289. -/
theorem row_143890 : ordinaryPi (FullData.A.row (143890 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 771289) := ⟨Elkies28.K28Z014.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143890 : Fin 149155) 771289
    Elkies28.K28Z014.datum160.translatedRoot Elkies28.K28Z014.datum161.translatedRoot Elkies28.K28Z014.datum162.translatedRoot
    Elkies28.K28Z014.datum160.exponent Elkies28.K28Z014.datum161.exponent Elkies28.K28Z014.datum162.exponent
    Elkies28.K28Z014.datum160.root Elkies28.K28Z014.datum161.root Elkies28.K28Z014.datum162.root
    61577 61578 61579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum160 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum160 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum160 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum161 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum161 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum161 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum162 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum162 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum162 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143890) =
      [(61577, 2), (61578, 2), (61579, 2)])

/-- Fully split scalar CSR row 143891, above 771431. -/
theorem row_143891 : ordinaryPi (FullData.A.row (143891 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 771431) := ⟨Elkies28.K28Z014.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143891 : Fin 149155) 771431
    Elkies28.K28Z014.datum167.translatedRoot Elkies28.K28Z014.datum168.translatedRoot Elkies28.K28Z014.datum169.translatedRoot
    Elkies28.K28Z014.datum167.exponent Elkies28.K28Z014.datum168.exponent Elkies28.K28Z014.datum169.exponent
    Elkies28.K28Z014.datum167.root Elkies28.K28Z014.datum168.root Elkies28.K28Z014.datum169.root
    61584 61585 61586
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum167 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum167 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum167 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum168 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum168 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum168 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum169 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum169 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum169 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61586, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143891) =
      [(61584, 2), (61585, 2), (61586, 2)])

/-- Fully split scalar CSR row 143892, above 771481. -/
theorem row_143892 : ordinaryPi (FullData.A.row (143892 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 771481) := ⟨Elkies28.K28Z014.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143892 : Fin 149155) 771481
    Elkies28.K28Z014.datum172.translatedRoot Elkies28.K28Z014.datum173.translatedRoot Elkies28.K28Z014.datum174.translatedRoot
    Elkies28.K28Z014.datum172.exponent Elkies28.K28Z014.datum173.exponent Elkies28.K28Z014.datum174.exponent
    Elkies28.K28Z014.datum172.root Elkies28.K28Z014.datum173.root Elkies28.K28Z014.datum174.root
    61589 61590 61591
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum172 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum172 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum172 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum173 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum173 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum173 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum174 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum174 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum174 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61591, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143892) =
      [(61589, 2), (61590, 2), (61591, 2)])

/-- Fully split scalar CSR row 143893, above 771527. -/
theorem row_143893 : ordinaryPi (FullData.A.row (143893 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 771527) := ⟨Elkies28.K28Z014.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143893 : Fin 149155) 771527
    Elkies28.K28Z014.datum176.translatedRoot Elkies28.K28Z014.datum177.translatedRoot Elkies28.K28Z014.datum178.translatedRoot
    Elkies28.K28Z014.datum176.exponent Elkies28.K28Z014.datum177.exponent Elkies28.K28Z014.datum178.exponent
    Elkies28.K28Z014.datum176.root Elkies28.K28Z014.datum177.root Elkies28.K28Z014.datum178.root
    61593 61594 61595
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum176 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum176 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum176 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum177 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum177 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum177 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum178 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum178 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum178 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61595, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143893) =
      [(61593, 2), (61594, 2), (61595, 2)])

/-- Fully split scalar CSR row 143894, above 771619. -/
theorem row_143894 : ordinaryPi (FullData.A.row (143894 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 771619) := ⟨Elkies28.K28Z014.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143894 : Fin 149155) 771619
    Elkies28.K28Z014.datum182.translatedRoot Elkies28.K28Z014.datum183.translatedRoot Elkies28.K28Z014.datum184.translatedRoot
    Elkies28.K28Z014.datum182.exponent Elkies28.K28Z014.datum183.exponent Elkies28.K28Z014.datum184.exponent
    Elkies28.K28Z014.datum182.root Elkies28.K28Z014.datum183.root Elkies28.K28Z014.datum184.root
    61599 61600 61601
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum182 ∈ Elkies28.K28C307.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum182 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum182 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum183 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum183 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum183 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum184 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum184 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum184 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61601, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143894) =
      [(61599, 2), (61600, 2), (61601, 2)])

/-- Fully split scalar CSR row 143895, above 771637. -/
theorem row_143895 : ordinaryPi (FullData.A.row (143895 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 771637) := ⟨Elkies28.K28Z014.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143895 : Fin 149155) 771637
    Elkies28.K28Z014.datum187.translatedRoot Elkies28.K28Z014.datum188.translatedRoot Elkies28.K28Z014.datum189.translatedRoot
    Elkies28.K28Z014.datum187.exponent Elkies28.K28Z014.datum188.exponent Elkies28.K28Z014.datum189.exponent
    Elkies28.K28Z014.datum187.root Elkies28.K28Z014.datum188.root Elkies28.K28Z014.datum189.root
    61604 61605 61606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum187 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum187 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum187 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum188 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum188 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum188 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum189 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum189 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum189 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143895) =
      [(61604, 2), (61605, 2), (61606, 2)])

/-- Fully split scalar CSR row 143896, above 771679. -/
theorem row_143896 : ordinaryPi (FullData.A.row (143896 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 771679) := ⟨Elkies28.K28Z014.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143896 : Fin 149155) 771679
    Elkies28.K28Z014.datum192.translatedRoot Elkies28.K28Z014.datum193.translatedRoot Elkies28.K28Z014.datum194.translatedRoot
    Elkies28.K28Z014.datum192.exponent Elkies28.K28Z014.datum193.exponent Elkies28.K28Z014.datum194.exponent
    Elkies28.K28Z014.datum192.root Elkies28.K28Z014.datum193.root Elkies28.K28Z014.datum194.root
    61609 61610 61611
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum192 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum192 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum192 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum193 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum193 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum193 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum194 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum194 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum194 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61611, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143896) =
      [(61609, 2), (61610, 2), (61611, 2)])

/-- Fully split scalar CSR row 143897, above 771781. -/
theorem row_143897 : ordinaryPi (FullData.A.row (143897 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 771781) := ⟨Elkies28.K28Z014.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143897 : Fin 149155) 771781
    Elkies28.K28Z014.datum199.translatedRoot Elkies28.K28Z014.datum200.translatedRoot Elkies28.K28Z014.datum201.translatedRoot
    Elkies28.K28Z014.datum199.exponent Elkies28.K28Z014.datum200.exponent Elkies28.K28Z014.datum201.exponent
    Elkies28.K28Z014.datum199.root Elkies28.K28Z014.datum200.root Elkies28.K28Z014.datum201.root
    61616 61617 61618
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum199 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum199 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum199 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum200 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum200 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum200 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum201 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum201 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum201 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61618, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143897) =
      [(61616, 2), (61617, 2), (61618, 2)])

/-- Fully split scalar CSR row 143898, above 771899. -/
theorem row_143898 : ordinaryPi (FullData.A.row (143898 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 771899) := ⟨Elkies28.K28Z014.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143898 : Fin 149155) 771899
    Elkies28.K28Z014.datum205.translatedRoot Elkies28.K28Z014.datum206.translatedRoot Elkies28.K28Z014.datum207.translatedRoot
    Elkies28.K28Z014.datum205.exponent Elkies28.K28Z014.datum206.exponent Elkies28.K28Z014.datum207.exponent
    Elkies28.K28Z014.datum205.root Elkies28.K28Z014.datum206.root Elkies28.K28Z014.datum207.root
    61622 61623 61624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum205 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum205 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum205 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum206 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum206 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum206 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum207 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum207 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum207 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143898) =
      [(61622, 2), (61623, 2), (61624, 2)])

/-- Fully split scalar CSR row 143899, above 771937. -/
theorem row_143899 : ordinaryPi (FullData.A.row (143899 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 771937) := ⟨Elkies28.K28Z014.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143899 : Fin 149155) 771937
    Elkies28.K28Z014.datum208.translatedRoot Elkies28.K28Z014.datum209.translatedRoot Elkies28.K28Z014.datum210.translatedRoot
    Elkies28.K28Z014.datum208.exponent Elkies28.K28Z014.datum209.exponent Elkies28.K28Z014.datum210.exponent
    Elkies28.K28Z014.datum208.root Elkies28.K28Z014.datum209.root Elkies28.K28Z014.datum210.root
    61625 61626 61627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum208 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum208 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum208 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum209 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum209 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum209 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum210 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum210 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum210 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143899) =
      [(61625, 2), (61626, 2), (61627, 2)])

/-- Fully split scalar CSR row 143900, above 772001. -/
theorem row_143900 : ordinaryPi (FullData.A.row (143900 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 772001) := ⟨Elkies28.K28Z014.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143900 : Fin 149155) 772001
    Elkies28.K28Z014.datum214.translatedRoot Elkies28.K28Z014.datum215.translatedRoot Elkies28.K28Z014.datum216.translatedRoot
    Elkies28.K28Z014.datum214.exponent Elkies28.K28Z014.datum215.exponent Elkies28.K28Z014.datum216.exponent
    Elkies28.K28Z014.datum214.root Elkies28.K28Z014.datum215.root Elkies28.K28Z014.datum216.root
    61631 61632 61633
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum214 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum214 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum214 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum215 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum215 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum215 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum216 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum216 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum216 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61633, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143900) =
      [(61631, 2), (61632, 2), (61633, 2)])

/-- Fully split scalar CSR row 143901, above 772003. -/
theorem row_143901 : ordinaryPi (FullData.A.row (143901 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 772003) := ⟨Elkies28.K28Z014.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143901 : Fin 149155) 772003
    Elkies28.K28Z014.datum217.translatedRoot Elkies28.K28Z014.datum218.translatedRoot Elkies28.K28Z014.datum219.translatedRoot
    Elkies28.K28Z014.datum217.exponent Elkies28.K28Z014.datum218.exponent Elkies28.K28Z014.datum219.exponent
    Elkies28.K28Z014.datum217.root Elkies28.K28Z014.datum218.root Elkies28.K28Z014.datum219.root
    61634 61635 61636
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum217 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum217 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum217 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum218 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum218 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum218 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum219 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum219 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum219 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61636, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143901) =
      [(61634, 2), (61635, 2), (61636, 2)])

/-- Fully split scalar CSR row 143902, above 772091. -/
theorem row_143902 : ordinaryPi (FullData.A.row (143902 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 772091) := ⟨Elkies28.K28Z014.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143902 : Fin 149155) 772091
    Elkies28.K28Z014.datum222.translatedRoot Elkies28.K28Z014.datum223.translatedRoot Elkies28.K28Z014.datum224.translatedRoot
    Elkies28.K28Z014.datum222.exponent Elkies28.K28Z014.datum223.exponent Elkies28.K28Z014.datum224.exponent
    Elkies28.K28Z014.datum222.root Elkies28.K28Z014.datum223.root Elkies28.K28Z014.datum224.root
    61639 61640 61641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum222 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum222 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum222 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum223 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum223 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum223 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum224 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum224 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum224 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143902) =
      [(61639, 2), (61640, 2), (61641, 2)])

/-- Fully split scalar CSR row 143903, above 772333. -/
theorem row_143903 : ordinaryPi (FullData.A.row (143903 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 772333) := ⟨Elkies28.K28Z014.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143903 : Fin 149155) 772333
    Elkies28.K28Z014.datum233.translatedRoot Elkies28.K28Z014.datum234.translatedRoot Elkies28.K28Z014.datum235.translatedRoot
    Elkies28.K28Z014.datum233.exponent Elkies28.K28Z014.datum234.exponent Elkies28.K28Z014.datum235.exponent
    Elkies28.K28Z014.datum233.root Elkies28.K28Z014.datum234.root Elkies28.K28Z014.datum235.root
    61650 61651 61652
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum233 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum233 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum233 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum234 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum234 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum234 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum235 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum235 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum235 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61652, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143903) =
      [(61650, 2), (61651, 2), (61652, 2)])

/-- Fully split scalar CSR row 143904, above 772591. -/
theorem row_143904 : ordinaryPi (FullData.A.row (143904 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 772591) := ⟨Elkies28.K28Z014.datum248.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143904 : Fin 149155) 772591
    Elkies28.K28Z014.datum248.translatedRoot Elkies28.K28Z014.datum249.translatedRoot Elkies28.K28Z014.datum250.translatedRoot
    Elkies28.K28Z014.datum248.exponent Elkies28.K28Z014.datum249.exponent Elkies28.K28Z014.datum250.exponent
    Elkies28.K28Z014.datum248.root Elkies28.K28Z014.datum249.root Elkies28.K28Z014.datum250.root
    61665 61666 61667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum248 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum248 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum248 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum249 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum249 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum249 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum250 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum250 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum250 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143904) =
      [(61665, 2), (61666, 2), (61667, 2)])

/-- Fully split scalar CSR row 143905, above 772631. -/
theorem row_143905 : ordinaryPi (FullData.A.row (143905 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 772631) := ⟨Elkies28.K28Z014.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143905 : Fin 149155) 772631
    Elkies28.K28Z014.datum252.translatedRoot Elkies28.K28Z014.datum253.translatedRoot Elkies28.K28Z014.datum254.translatedRoot
    Elkies28.K28Z014.datum252.exponent Elkies28.K28Z014.datum253.exponent Elkies28.K28Z014.datum254.exponent
    Elkies28.K28Z014.datum252.root Elkies28.K28Z014.datum253.root Elkies28.K28Z014.datum254.root
    61669 61670 61671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum252 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum252 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum252 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum253 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum253 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum253 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum254 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum254 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum254 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143905) =
      [(61669, 2), (61670, 2), (61671, 2)])

/-- Fully split scalar CSR row 143906, above 772669. -/
theorem row_143906 : ordinaryPi (FullData.A.row (143906 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 772669) := ⟨Elkies28.K28Z014.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143906 : Fin 149155) 772669
    Elkies28.K28Z014.datum259.translatedRoot Elkies28.K28Z014.datum260.translatedRoot Elkies28.K28Z014.datum261.translatedRoot
    Elkies28.K28Z014.datum259.exponent Elkies28.K28Z014.datum260.exponent Elkies28.K28Z014.datum261.exponent
    Elkies28.K28Z014.datum259.root Elkies28.K28Z014.datum260.root Elkies28.K28Z014.datum261.root
    61676 61677 61678
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum259 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum259 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum259 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum260 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum260 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum260 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum261 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum261 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum261 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61678, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143906) =
      [(61676, 2), (61677, 2), (61678, 2)])

/-- Fully split scalar CSR row 143907, above 772847. -/
theorem row_143907 : ordinaryPi (FullData.A.row (143907 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 772847) := ⟨Elkies28.K28Z014.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143907 : Fin 149155) 772847
    Elkies28.K28Z014.datum268.translatedRoot Elkies28.K28Z014.datum269.translatedRoot Elkies28.K28Z014.datum270.translatedRoot
    Elkies28.K28Z014.datum268.exponent Elkies28.K28Z014.datum269.exponent Elkies28.K28Z014.datum270.exponent
    Elkies28.K28Z014.datum268.root Elkies28.K28Z014.datum269.root Elkies28.K28Z014.datum270.root
    61685 61686 61687
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum268 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum268 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum268 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum269 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum269 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum269 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum270 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum270 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum270 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61687, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143907) =
      [(61685, 2), (61686, 2), (61687, 2)])

/-- Fully split scalar CSR row 143908, above 772853. -/
theorem row_143908 : ordinaryPi (FullData.A.row (143908 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 772853) := ⟨Elkies28.K28Z014.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143908 : Fin 149155) 772853
    Elkies28.K28Z014.datum271.translatedRoot Elkies28.K28Z014.datum272.translatedRoot Elkies28.K28Z014.datum273.translatedRoot
    Elkies28.K28Z014.datum271.exponent Elkies28.K28Z014.datum272.exponent Elkies28.K28Z014.datum273.exponent
    Elkies28.K28Z014.datum271.root Elkies28.K28Z014.datum272.root Elkies28.K28Z014.datum273.root
    61688 61689 61690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum271 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum271 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum271 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum272 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum272 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum272 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum273 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum273 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum273 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143908) =
      [(61688, 2), (61689, 2), (61690, 2)])

/-- Fully split scalar CSR row 143909, above 772987. -/
theorem row_143909 : ordinaryPi (FullData.A.row (143909 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 772987) := ⟨Elkies28.K28Z014.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143909 : Fin 149155) 772987
    Elkies28.K28Z014.datum281.translatedRoot Elkies28.K28Z014.datum282.translatedRoot Elkies28.K28Z014.datum283.translatedRoot
    Elkies28.K28Z014.datum281.exponent Elkies28.K28Z014.datum282.exponent Elkies28.K28Z014.datum283.exponent
    Elkies28.K28Z014.datum281.root Elkies28.K28Z014.datum282.root Elkies28.K28Z014.datum283.root
    61698 61699 61700
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum281 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum281 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum281 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum282 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum282 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum282 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum283 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum283 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum283 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61700, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143909) =
      [(61698, 2), (61699, 2), (61700, 2)])

/-- Fully split scalar CSR row 143910, above 773023. -/
theorem row_143910 : ordinaryPi (FullData.A.row (143910 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773023) := ⟨Elkies28.K28Z014.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143910 : Fin 149155) 773023
    Elkies28.K28Z014.datum284.translatedRoot Elkies28.K28Z014.datum285.translatedRoot Elkies28.K28Z014.datum286.translatedRoot
    Elkies28.K28Z014.datum284.exponent Elkies28.K28Z014.datum285.exponent Elkies28.K28Z014.datum286.exponent
    Elkies28.K28Z014.datum284.root Elkies28.K28Z014.datum285.root Elkies28.K28Z014.datum286.root
    61701 61702 61703
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum284 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum284 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum284 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum285 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum285 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum285 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum286 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum286 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum286 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61703, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143910) =
      [(61701, 2), (61702, 2), (61703, 2)])

/-- Fully split scalar CSR row 143911, above 773063. -/
theorem row_143911 : ordinaryPi (FullData.A.row (143911 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773063) := ⟨Elkies28.K28Z014.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143911 : Fin 149155) 773063
    Elkies28.K28Z014.datum290.translatedRoot Elkies28.K28Z014.datum291.translatedRoot Elkies28.K28Z014.datum292.translatedRoot
    Elkies28.K28Z014.datum290.exponent Elkies28.K28Z014.datum291.exponent Elkies28.K28Z014.datum292.exponent
    Elkies28.K28Z014.datum290.root Elkies28.K28Z014.datum291.root Elkies28.K28Z014.datum292.root
    61707 61708 61709
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum290 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum290 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum290 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum291 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum291 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum291 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum292 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum292 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum292 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61709, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143911) =
      [(61707, 2), (61708, 2), (61709, 2)])

/-- Fully split scalar CSR row 143912, above 773081. -/
theorem row_143912 : ordinaryPi (FullData.A.row (143912 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773081) := ⟨Elkies28.K28Z014.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143912 : Fin 149155) 773081
    Elkies28.K28Z014.datum293.translatedRoot Elkies28.K28Z014.datum294.translatedRoot Elkies28.K28Z014.datum295.translatedRoot
    Elkies28.K28Z014.datum293.exponent Elkies28.K28Z014.datum294.exponent Elkies28.K28Z014.datum295.exponent
    Elkies28.K28Z014.datum293.root Elkies28.K28Z014.datum294.root Elkies28.K28Z014.datum295.root
    61710 61711 61712
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum293 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum293 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum293 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum294 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum294 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum294 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum295 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum295 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum295 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61712, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143912) =
      [(61710, 2), (61711, 2), (61712, 2)])

/-- Fully split scalar CSR row 143913, above 773239. -/
theorem row_143913 : ordinaryPi (FullData.A.row (143913 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773239) := ⟨Elkies28.K28Z014.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143913 : Fin 149155) 773239
    Elkies28.K28Z014.datum301.translatedRoot Elkies28.K28Z014.datum302.translatedRoot Elkies28.K28Z014.datum303.translatedRoot
    Elkies28.K28Z014.datum301.exponent Elkies28.K28Z014.datum302.exponent Elkies28.K28Z014.datum303.exponent
    Elkies28.K28Z014.datum301.root Elkies28.K28Z014.datum302.root Elkies28.K28Z014.datum303.root
    61718 61719 61720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum301 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum301 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum301 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum302 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum302 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum302 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum303 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum303 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum303 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143913) =
      [(61718, 2), (61719, 2), (61720, 2)])

/-- Fully split scalar CSR row 143914, above 773251. -/
theorem row_143914 : ordinaryPi (FullData.A.row (143914 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773251) := ⟨Elkies28.K28Z014.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143914 : Fin 149155) 773251
    Elkies28.K28Z014.datum305.translatedRoot Elkies28.K28Z014.datum306.translatedRoot Elkies28.K28Z014.datum307.translatedRoot
    Elkies28.K28Z014.datum305.exponent Elkies28.K28Z014.datum306.exponent Elkies28.K28Z014.datum307.exponent
    Elkies28.K28Z014.datum305.root Elkies28.K28Z014.datum306.root Elkies28.K28Z014.datum307.root
    61722 61723 61724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum305 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum305 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum305 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum306 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum306 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum306 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum307 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum307 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum307 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143914) =
      [(61722, 2), (61723, 2), (61724, 2)])

/-- Fully split scalar CSR row 143915, above 773273. -/
theorem row_143915 : ordinaryPi (FullData.A.row (143915 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773273) := ⟨Elkies28.K28Z014.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143915 : Fin 149155) 773273
    Elkies28.K28Z014.datum308.translatedRoot Elkies28.K28Z014.datum309.translatedRoot Elkies28.K28Z014.datum310.translatedRoot
    Elkies28.K28Z014.datum308.exponent Elkies28.K28Z014.datum309.exponent Elkies28.K28Z014.datum310.exponent
    Elkies28.K28Z014.datum308.root Elkies28.K28Z014.datum309.root Elkies28.K28Z014.datum310.root
    61725 61726 61727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum308 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum308 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum308 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum309 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum309 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum309 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum310 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum310 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum310 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143915) =
      [(61725, 2), (61726, 2), (61727, 2)])

/-- Fully split scalar CSR row 143916, above 773317. -/
theorem row_143916 : ordinaryPi (FullData.A.row (143916 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773317) := ⟨Elkies28.K28Z014.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143916 : Fin 149155) 773317
    Elkies28.K28Z014.datum311.translatedRoot Elkies28.K28Z014.datum312.translatedRoot Elkies28.K28Z014.datum313.translatedRoot
    Elkies28.K28Z014.datum311.exponent Elkies28.K28Z014.datum312.exponent Elkies28.K28Z014.datum313.exponent
    Elkies28.K28Z014.datum311.root Elkies28.K28Z014.datum312.root Elkies28.K28Z014.datum313.root
    61728 61729 61730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum311 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum311 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum311 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum312 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum312 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum312 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum313 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum313 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum313 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143916) =
      [(61728, 2), (61729, 2), (61730, 2)])

/-- Fully split scalar CSR row 143917, above 773341. -/
theorem row_143917 : ordinaryPi (FullData.A.row (143917 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773341) := ⟨Elkies28.K28Z014.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143917 : Fin 149155) 773341
    Elkies28.K28Z014.datum314.translatedRoot Elkies28.K28Z014.datum315.translatedRoot Elkies28.K28Z014.datum316.translatedRoot
    Elkies28.K28Z014.datum314.exponent Elkies28.K28Z014.datum315.exponent Elkies28.K28Z014.datum316.exponent
    Elkies28.K28Z014.datum314.root Elkies28.K28Z014.datum315.root Elkies28.K28Z014.datum316.root
    61731 61732 61733
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum314 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum314 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum314 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum315 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum315 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum315 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum316 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum316 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum316 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61733, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143917) =
      [(61731, 2), (61732, 2), (61733, 2)])

/-- Fully split scalar CSR row 143918, above 773363. -/
theorem row_143918 : ordinaryPi (FullData.A.row (143918 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773363) := ⟨Elkies28.K28Z014.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143918 : Fin 149155) 773363
    Elkies28.K28Z014.datum317.translatedRoot Elkies28.K28Z014.datum318.translatedRoot Elkies28.K28Z014.datum319.translatedRoot
    Elkies28.K28Z014.datum317.exponent Elkies28.K28Z014.datum318.exponent Elkies28.K28Z014.datum319.exponent
    Elkies28.K28Z014.datum317.root Elkies28.K28Z014.datum318.root Elkies28.K28Z014.datum319.root
    61734 61735 61736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum317 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum317 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum317 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum318 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum318 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum318 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum319 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum319 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum319 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143918) =
      [(61734, 2), (61735, 2), (61736, 2)])

/-- Fully split scalar CSR row 143919, above 773407. -/
theorem row_143919 : ordinaryPi (FullData.A.row (143919 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773407) := ⟨Elkies28.K28Z014.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143919 : Fin 149155) 773407
    Elkies28.K28Z014.datum322.translatedRoot Elkies28.K28Z014.datum323.translatedRoot Elkies28.K28Z014.datum324.translatedRoot
    Elkies28.K28Z014.datum322.exponent Elkies28.K28Z014.datum323.exponent Elkies28.K28Z014.datum324.exponent
    Elkies28.K28Z014.datum322.root Elkies28.K28Z014.datum323.root Elkies28.K28Z014.datum324.root
    61739 61740 61741
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum322 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum322 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum322 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum323 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum323 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum323 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum324 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum324 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum324 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61741, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143919) =
      [(61739, 2), (61740, 2), (61741, 2)])

/-- Fully split scalar CSR row 143920, above 773569. -/
theorem row_143920 : ordinaryPi (FullData.A.row (143920 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773569) := ⟨Elkies28.K28Z014.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143920 : Fin 149155) 773569
    Elkies28.K28Z014.datum331.translatedRoot Elkies28.K28Z014.datum332.translatedRoot Elkies28.K28Z014.datum333.translatedRoot
    Elkies28.K28Z014.datum331.exponent Elkies28.K28Z014.datum332.exponent Elkies28.K28Z014.datum333.exponent
    Elkies28.K28Z014.datum331.root Elkies28.K28Z014.datum332.root Elkies28.K28Z014.datum333.root
    61748 61749 61750
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum331 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum331 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum331 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum332 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum332 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum332 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum333 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum333 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum333 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61750, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143920) =
      [(61748, 2), (61749, 2), (61750, 2)])

/-- Fully split scalar CSR row 143921, above 773603. -/
theorem row_143921 : ordinaryPi (FullData.A.row (143921 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773603) := ⟨Elkies28.K28Z014.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143921 : Fin 149155) 773603
    Elkies28.K28Z014.datum336.translatedRoot Elkies28.K28Z014.datum337.translatedRoot Elkies28.K28Z014.datum338.translatedRoot
    Elkies28.K28Z014.datum336.exponent Elkies28.K28Z014.datum337.exponent Elkies28.K28Z014.datum338.exponent
    Elkies28.K28Z014.datum336.root Elkies28.K28Z014.datum337.root Elkies28.K28Z014.datum338.root
    61753 61754 61755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum336 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum336 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum336 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum337 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum337 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum337 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum338 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum338 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum338 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143921) =
      [(61753, 2), (61754, 2), (61755, 2)])

/-- Fully split scalar CSR row 143922, above 773611. -/
theorem row_143922 : ordinaryPi (FullData.A.row (143922 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773611) := ⟨Elkies28.K28Z014.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143922 : Fin 149155) 773611
    Elkies28.K28Z014.datum340.translatedRoot Elkies28.K28Z014.datum341.translatedRoot Elkies28.K28Z014.datum342.translatedRoot
    Elkies28.K28Z014.datum340.exponent Elkies28.K28Z014.datum341.exponent Elkies28.K28Z014.datum342.exponent
    Elkies28.K28Z014.datum340.root Elkies28.K28Z014.datum341.root Elkies28.K28Z014.datum342.root
    61757 61758 61759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum340 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum340 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum340 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum341 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum341 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum341 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum342 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum342 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum342 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143922) =
      [(61757, 2), (61758, 2), (61759, 2)])

/-- Fully split scalar CSR row 143923, above 773767. -/
theorem row_143923 : ordinaryPi (FullData.A.row (143923 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773767) := ⟨Elkies28.K28Z014.datum349.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143923 : Fin 149155) 773767
    Elkies28.K28Z014.datum349.translatedRoot Elkies28.K28Z014.datum350.translatedRoot Elkies28.K28Z014.datum351.translatedRoot
    Elkies28.K28Z014.datum349.exponent Elkies28.K28Z014.datum350.exponent Elkies28.K28Z014.datum351.exponent
    Elkies28.K28Z014.datum349.root Elkies28.K28Z014.datum350.root Elkies28.K28Z014.datum351.root
    61766 61767 61768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum349 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum349 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum349 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum350 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum350 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum350 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum351 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum351 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum351 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143923) =
      [(61766, 2), (61767, 2), (61768, 2)])

/-- Fully split scalar CSR row 143924, above 773879. -/
theorem row_143924 : ordinaryPi (FullData.A.row (143924 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773879) := ⟨Elkies28.K28Z014.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143924 : Fin 149155) 773879
    Elkies28.K28Z014.datum355.translatedRoot Elkies28.K28Z014.datum356.translatedRoot Elkies28.K28Z014.datum357.translatedRoot
    Elkies28.K28Z014.datum355.exponent Elkies28.K28Z014.datum356.exponent Elkies28.K28Z014.datum357.exponent
    Elkies28.K28Z014.datum355.root Elkies28.K28Z014.datum356.root Elkies28.K28Z014.datum357.root
    61772 61773 61774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum355 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum355 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum355 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum356 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum356 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum356 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum357 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum357 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum357 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143924) =
      [(61772, 2), (61773, 2), (61774, 2)])

/-- Fully split scalar CSR row 143925, above 773897. -/
theorem row_143925 : ordinaryPi (FullData.A.row (143925 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773897) := ⟨Elkies28.K28Z014.datum358.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143925 : Fin 149155) 773897
    Elkies28.K28Z014.datum358.translatedRoot Elkies28.K28Z014.datum359.translatedRoot Elkies28.K28Z014.datum360.translatedRoot
    Elkies28.K28Z014.datum358.exponent Elkies28.K28Z014.datum359.exponent Elkies28.K28Z014.datum360.exponent
    Elkies28.K28Z014.datum358.root Elkies28.K28Z014.datum359.root Elkies28.K28Z014.datum360.root
    61775 61776 61777
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum358 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum358 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum358 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum359 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum359 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum359 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum360 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum360 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum360 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61777, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143925) =
      [(61775, 2), (61776, 2), (61777, 2)])

/-- Fully split scalar CSR row 143926, above 774017. -/
theorem row_143926 : ordinaryPi (FullData.A.row (143926 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774017) := ⟨Elkies28.K28Z014.datum367.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143926 : Fin 149155) 774017
    Elkies28.K28Z014.datum367.translatedRoot Elkies28.K28Z014.datum368.translatedRoot Elkies28.K28Z014.datum369.translatedRoot
    Elkies28.K28Z014.datum367.exponent Elkies28.K28Z014.datum368.exponent Elkies28.K28Z014.datum369.exponent
    Elkies28.K28Z014.datum367.root Elkies28.K28Z014.datum368.root Elkies28.K28Z014.datum369.root
    61784 61785 61786
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum367 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum367 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum367 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum368 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum368 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum368 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum369 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum369 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum369 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61786, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143926) =
      [(61784, 2), (61785, 2), (61786, 2)])

/-- Fully split scalar CSR row 143927, above 774047. -/
theorem row_143927 : ordinaryPi (FullData.A.row (143927 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774047) := ⟨Elkies28.K28Z014.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143927 : Fin 149155) 774047
    Elkies28.K28Z014.datum370.translatedRoot Elkies28.K28Z014.datum371.translatedRoot Elkies28.K28Z014.datum372.translatedRoot
    Elkies28.K28Z014.datum370.exponent Elkies28.K28Z014.datum371.exponent Elkies28.K28Z014.datum372.exponent
    Elkies28.K28Z014.datum370.root Elkies28.K28Z014.datum371.root Elkies28.K28Z014.datum372.root
    61787 61788 61789
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum370 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum370 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum370 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum371 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum371 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum371 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum372 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum372 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum372 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61789, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143927) =
      [(61787, 2), (61788, 2), (61789, 2)])

/-- Fully split scalar CSR row 143928, above 774181. -/
theorem row_143928 : ordinaryPi (FullData.A.row (143928 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774181) := ⟨Elkies28.K28Z014.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143928 : Fin 149155) 774181
    Elkies28.K28Z014.datum378.translatedRoot Elkies28.K28Z014.datum379.translatedRoot Elkies28.K28Z014.datum380.translatedRoot
    Elkies28.K28Z014.datum378.exponent Elkies28.K28Z014.datum379.exponent Elkies28.K28Z014.datum380.exponent
    Elkies28.K28Z014.datum378.root Elkies28.K28Z014.datum379.root Elkies28.K28Z014.datum380.root
    61795 61796 61797
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum378 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum378 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum378 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum379 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum379 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum379 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum380 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum380 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum380 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61797, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143928) =
      [(61795, 2), (61796, 2), (61797, 2)])

/-- Fully split scalar CSR row 143929, above 774217. -/
theorem row_143929 : ordinaryPi (FullData.A.row (143929 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774217) := ⟨Elkies28.K28Z014.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143929 : Fin 149155) 774217
    Elkies28.K28Z014.datum382.translatedRoot Elkies28.K28Z014.datum383.translatedRoot Elkies28.K28Z014.datum384.translatedRoot
    Elkies28.K28Z014.datum382.exponent Elkies28.K28Z014.datum383.exponent Elkies28.K28Z014.datum384.exponent
    Elkies28.K28Z014.datum382.root Elkies28.K28Z014.datum383.root Elkies28.K28Z014.datum384.root
    61799 61800 61801
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum382 ∈ Elkies28.K28C308.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum382 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum382 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum383 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum383 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum383 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum384 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum384 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum384 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61801, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143929) =
      [(61799, 2), (61800, 2), (61801, 2)])

/-- Fully split scalar CSR row 143930, above 774229. -/
theorem row_143930 : ordinaryPi (FullData.A.row (143930 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774229) := ⟨Elkies28.K28Z014.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143930 : Fin 149155) 774229
    Elkies28.K28Z014.datum386.translatedRoot Elkies28.K28Z014.datum387.translatedRoot Elkies28.K28Z014.datum388.translatedRoot
    Elkies28.K28Z014.datum386.exponent Elkies28.K28Z014.datum387.exponent Elkies28.K28Z014.datum388.exponent
    Elkies28.K28Z014.datum386.root Elkies28.K28Z014.datum387.root Elkies28.K28Z014.datum388.root
    61803 61804 61805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum386 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum386 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum386 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum387 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum387 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum387 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum388 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum388 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum388 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143930) =
      [(61803, 2), (61804, 2), (61805, 2)])

/-- Fully split scalar CSR row 143931, above 774467. -/
theorem row_143931 : ordinaryPi (FullData.A.row (143931 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774467) := ⟨Elkies28.K28Z014.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143931 : Fin 149155) 774467
    Elkies28.K28Z014.datum399.translatedRoot Elkies28.K28Z014.datum400.translatedRoot Elkies28.K28Z014.datum401.translatedRoot
    Elkies28.K28Z014.datum399.exponent Elkies28.K28Z014.datum400.exponent Elkies28.K28Z014.datum401.exponent
    Elkies28.K28Z014.datum399.root Elkies28.K28Z014.datum400.root Elkies28.K28Z014.datum401.root
    61816 61817 61818
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum399 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum399 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum399 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum400 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum400 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum400 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum401 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum401 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum401 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61818, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143931) =
      [(61816, 2), (61817, 2), (61818, 2)])

/-- Fully split scalar CSR row 143932, above 774511. -/
theorem row_143932 : ordinaryPi (FullData.A.row (143932 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774511) := ⟨Elkies28.K28Z014.datum403.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143932 : Fin 149155) 774511
    Elkies28.K28Z014.datum403.translatedRoot Elkies28.K28Z014.datum404.translatedRoot Elkies28.K28Z014.datum405.translatedRoot
    Elkies28.K28Z014.datum403.exponent Elkies28.K28Z014.datum404.exponent Elkies28.K28Z014.datum405.exponent
    Elkies28.K28Z014.datum403.root Elkies28.K28Z014.datum404.root Elkies28.K28Z014.datum405.root
    61820 61821 61822
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum403 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum403 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum403 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum404 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum404 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum404 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum405 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum405 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum405 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61822, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143932) =
      [(61820, 2), (61821, 2), (61822, 2)])

/-- Fully split scalar CSR row 143933, above 774551. -/
theorem row_143933 : ordinaryPi (FullData.A.row (143933 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774551) := ⟨Elkies28.K28Z014.datum407.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143933 : Fin 149155) 774551
    Elkies28.K28Z014.datum407.translatedRoot Elkies28.K28Z014.datum408.translatedRoot Elkies28.K28Z014.datum409.translatedRoot
    Elkies28.K28Z014.datum407.exponent Elkies28.K28Z014.datum408.exponent Elkies28.K28Z014.datum409.exponent
    Elkies28.K28Z014.datum407.root Elkies28.K28Z014.datum408.root Elkies28.K28Z014.datum409.root
    61824 61825 61826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum407 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum407 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum407 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum408 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum408 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum408 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum409 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum409 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum409 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143933) =
      [(61824, 2), (61825, 2), (61826, 2)])

/-- Fully split scalar CSR row 143934, above 774577. -/
theorem row_143934 : ordinaryPi (FullData.A.row (143934 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774577) := ⟨Elkies28.K28Z014.datum410.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143934 : Fin 149155) 774577
    Elkies28.K28Z014.datum410.translatedRoot Elkies28.K28Z014.datum411.translatedRoot Elkies28.K28Z014.datum412.translatedRoot
    Elkies28.K28Z014.datum410.exponent Elkies28.K28Z014.datum411.exponent Elkies28.K28Z014.datum412.exponent
    Elkies28.K28Z014.datum410.root Elkies28.K28Z014.datum411.root Elkies28.K28Z014.datum412.root
    61827 61828 61829
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum410 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum410 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum410 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum411 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum411 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum411 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum412 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum412 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum412 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61829, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143934) =
      [(61827, 2), (61828, 2), (61829, 2)])

/-- Fully split scalar CSR row 143935, above 774593. -/
theorem row_143935 : ordinaryPi (FullData.A.row (143935 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774593) := ⟨Elkies28.K28Z014.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143935 : Fin 149155) 774593
    Elkies28.K28Z014.datum415.translatedRoot Elkies28.K28Z014.datum416.translatedRoot Elkies28.K28Z014.datum417.translatedRoot
    Elkies28.K28Z014.datum415.exponent Elkies28.K28Z014.datum416.exponent Elkies28.K28Z014.datum417.exponent
    Elkies28.K28Z014.datum415.root Elkies28.K28Z014.datum416.root Elkies28.K28Z014.datum417.root
    61832 61833 61834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum415 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum415 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum415 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum416 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum416 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum416 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum417 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum417 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum417 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143935) =
      [(61832, 2), (61833, 2), (61834, 2)])

/-- Fully split scalar CSR row 143936, above 774703. -/
theorem row_143936 : ordinaryPi (FullData.A.row (143936 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774703) := ⟨Elkies28.K28Z014.datum423.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143936 : Fin 149155) 774703
    Elkies28.K28Z014.datum423.translatedRoot Elkies28.K28Z014.datum424.translatedRoot Elkies28.K28Z014.datum425.translatedRoot
    Elkies28.K28Z014.datum423.exponent Elkies28.K28Z014.datum424.exponent Elkies28.K28Z014.datum425.exponent
    Elkies28.K28Z014.datum423.root Elkies28.K28Z014.datum424.root Elkies28.K28Z014.datum425.root
    61840 61841 61842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum423 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum423 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum423 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum424 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum424 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum424 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum425 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum425 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum425 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143936) =
      [(61840, 2), (61841, 2), (61842, 2)])

/-- Fully split scalar CSR row 143937, above 774791. -/
theorem row_143937 : ordinaryPi (FullData.A.row (143937 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774791) := ⟨Elkies28.K28Z014.datum427.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143937 : Fin 149155) 774791
    Elkies28.K28Z014.datum427.translatedRoot Elkies28.K28Z014.datum428.translatedRoot Elkies28.K28Z014.datum429.translatedRoot
    Elkies28.K28Z014.datum427.exponent Elkies28.K28Z014.datum428.exponent Elkies28.K28Z014.datum429.exponent
    Elkies28.K28Z014.datum427.root Elkies28.K28Z014.datum428.root Elkies28.K28Z014.datum429.root
    61844 61845 61846
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum427 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum427 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum427 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum428 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum428 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum428 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum429 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum429 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum429 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61846, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143937) =
      [(61844, 2), (61845, 2), (61846, 2)])

/-- Fully split scalar CSR row 143938, above 774833. -/
theorem row_143938 : ordinaryPi (FullData.A.row (143938 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774833) := ⟨Elkies28.K28Z014.datum431.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143938 : Fin 149155) 774833
    Elkies28.K28Z014.datum431.translatedRoot Elkies28.K28Z014.datum432.translatedRoot Elkies28.K28Z014.datum433.translatedRoot
    Elkies28.K28Z014.datum431.exponent Elkies28.K28Z014.datum432.exponent Elkies28.K28Z014.datum433.exponent
    Elkies28.K28Z014.datum431.root Elkies28.K28Z014.datum432.root Elkies28.K28Z014.datum433.root
    61848 61849 61850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum431 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum431 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum431 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum432 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum432 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum432 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum433 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum433 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum433 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143938) =
      [(61848, 2), (61849, 2), (61850, 2)])

/-- Fully split scalar CSR row 143939, above 774863. -/
theorem row_143939 : ordinaryPi (FullData.A.row (143939 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774863) := ⟨Elkies28.K28Z014.datum435.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143939 : Fin 149155) 774863
    Elkies28.K28Z014.datum435.translatedRoot Elkies28.K28Z014.datum436.translatedRoot Elkies28.K28Z014.datum437.translatedRoot
    Elkies28.K28Z014.datum435.exponent Elkies28.K28Z014.datum436.exponent Elkies28.K28Z014.datum437.exponent
    Elkies28.K28Z014.datum435.root Elkies28.K28Z014.datum436.root Elkies28.K28Z014.datum437.root
    61852 61853 61854
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum435 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum435 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum435 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum436 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum436 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum436 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum437 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum437 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum437 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61854, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143939) =
      [(61852, 2), (61853, 2), (61854, 2)])

/-- Fully split scalar CSR row 143940, above 774931. -/
theorem row_143940 : ordinaryPi (FullData.A.row (143940 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774931) := ⟨Elkies28.K28Z014.datum441.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143940 : Fin 149155) 774931
    Elkies28.K28Z014.datum441.translatedRoot Elkies28.K28Z014.datum442.translatedRoot Elkies28.K28Z014.datum443.translatedRoot
    Elkies28.K28Z014.datum441.exponent Elkies28.K28Z014.datum442.exponent Elkies28.K28Z014.datum443.exponent
    Elkies28.K28Z014.datum441.root Elkies28.K28Z014.datum442.root Elkies28.K28Z014.datum443.root
    61858 61859 61860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum441 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum441 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum441 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum442 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum442 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum442 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum443 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum443 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum443 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143940) =
      [(61858, 2), (61859, 2), (61860, 2)])

/-- Fully split scalar CSR row 143941, above 774997. -/
theorem row_143941 : ordinaryPi (FullData.A.row (143941 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 774997) := ⟨Elkies28.K28Z014.datum445.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143941 : Fin 149155) 774997
    Elkies28.K28Z014.datum445.translatedRoot Elkies28.K28Z014.datum446.translatedRoot Elkies28.K28Z014.datum447.translatedRoot
    Elkies28.K28Z014.datum445.exponent Elkies28.K28Z014.datum446.exponent Elkies28.K28Z014.datum447.exponent
    Elkies28.K28Z014.datum445.root Elkies28.K28Z014.datum446.root Elkies28.K28Z014.datum447.root
    61862 61863 61864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum445 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum445 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum445 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum446 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum446 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum446 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum447 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum447 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum447 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143941) =
      [(61862, 2), (61863, 2), (61864, 2)])

/-- Fully split scalar CSR row 143942, above 775057. -/
theorem row_143942 : ordinaryPi (FullData.A.row (143942 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775057) := ⟨Elkies28.K28Z014.datum449.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143942 : Fin 149155) 775057
    Elkies28.K28Z014.datum449.translatedRoot Elkies28.K28Z014.datum450.translatedRoot Elkies28.K28Z014.datum451.translatedRoot
    Elkies28.K28Z014.datum449.exponent Elkies28.K28Z014.datum450.exponent Elkies28.K28Z014.datum451.exponent
    Elkies28.K28Z014.datum449.root Elkies28.K28Z014.datum450.root Elkies28.K28Z014.datum451.root
    61866 61867 61868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum449 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum449 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum449 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum450 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum450 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum450 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum451 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum451 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum451 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143942) =
      [(61866, 2), (61867, 2), (61868, 2)])

/-- Fully split scalar CSR row 143943, above 775079. -/
theorem row_143943 : ordinaryPi (FullData.A.row (143943 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775079) := ⟨Elkies28.K28Z014.datum452.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143943 : Fin 149155) 775079
    Elkies28.K28Z014.datum452.translatedRoot Elkies28.K28Z014.datum453.translatedRoot Elkies28.K28Z014.datum454.translatedRoot
    Elkies28.K28Z014.datum452.exponent Elkies28.K28Z014.datum453.exponent Elkies28.K28Z014.datum454.exponent
    Elkies28.K28Z014.datum452.root Elkies28.K28Z014.datum453.root Elkies28.K28Z014.datum454.root
    61869 61870 61871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum452 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum452 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum452 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum453 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum453 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum453 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum454 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum454 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum454 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143943) =
      [(61869, 2), (61870, 2), (61871, 2)])

/-- Fully split scalar CSR row 143944, above 775147. -/
theorem row_143944 : ordinaryPi (FullData.A.row (143944 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775147) := ⟨Elkies28.K28Z014.datum458.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143944 : Fin 149155) 775147
    Elkies28.K28Z014.datum458.translatedRoot Elkies28.K28Z014.datum459.translatedRoot Elkies28.K28Z014.datum460.translatedRoot
    Elkies28.K28Z014.datum458.exponent Elkies28.K28Z014.datum459.exponent Elkies28.K28Z014.datum460.exponent
    Elkies28.K28Z014.datum458.root Elkies28.K28Z014.datum459.root Elkies28.K28Z014.datum460.root
    61875 61876 61877
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum458 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum458 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum458 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum459 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum459 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum459 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum460 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum460 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum460 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61877, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143944) =
      [(61875, 2), (61876, 2), (61877, 2)])

/-- Fully split scalar CSR row 143945, above 775273. -/
theorem row_143945 : ordinaryPi (FullData.A.row (143945 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775273) := ⟨Elkies28.K28Z014.datum466.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143945 : Fin 149155) 775273
    Elkies28.K28Z014.datum466.translatedRoot Elkies28.K28Z014.datum467.translatedRoot Elkies28.K28Z014.datum468.translatedRoot
    Elkies28.K28Z014.datum466.exponent Elkies28.K28Z014.datum467.exponent Elkies28.K28Z014.datum468.exponent
    Elkies28.K28Z014.datum466.root Elkies28.K28Z014.datum467.root Elkies28.K28Z014.datum468.root
    61883 61884 61885
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum466 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum466 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum466 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum466 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum466 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum467 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum467 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum467 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum468 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum468 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum468 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61885, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143945) =
      [(61883, 2), (61884, 2), (61885, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
