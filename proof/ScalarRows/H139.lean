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
/-- Fully split scalar CSR row 147546, above 1063849. -/
theorem row_147546 : ordinaryPi (FullData.A.row (147546 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063849) := ⟨Elkies28.K28Z035.datum668.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147546 : Fin 149155) 1063849
    Elkies28.K28Z035.datum668.translatedRoot Elkies28.K28Z035.datum669.translatedRoot Elkies28.K28Z035.datum670.translatedRoot
    Elkies28.K28Z035.datum668.exponent Elkies28.K28Z035.datum669.exponent Elkies28.K28Z035.datum670.exponent
    Elkies28.K28Z035.datum668.root Elkies28.K28Z035.datum669.root Elkies28.K28Z035.datum670.root
    83085 83086 83087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum668 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum668 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum668 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum669 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum669 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum669 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum670 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum670 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum670 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147546) =
      [(83085, 2), (83086, 2), (83087, 2)])

/-- Fully split scalar CSR row 147547, above 1063891. -/
theorem row_147547 : ordinaryPi (FullData.A.row (147547 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063891) := ⟨Elkies28.K28Z035.datum673.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147547 : Fin 149155) 1063891
    Elkies28.K28Z035.datum673.translatedRoot Elkies28.K28Z035.datum674.translatedRoot Elkies28.K28Z035.datum675.translatedRoot
    Elkies28.K28Z035.datum673.exponent Elkies28.K28Z035.datum674.exponent Elkies28.K28Z035.datum675.exponent
    Elkies28.K28Z035.datum673.root Elkies28.K28Z035.datum674.root Elkies28.K28Z035.datum675.root
    83090 83091 83092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum673 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum673 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum673 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum674 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum674 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum674 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum675 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum675 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum675 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147547) =
      [(83090, 2), (83091, 2), (83092, 2)])

/-- Fully split scalar CSR row 147548, above 1063919. -/
theorem row_147548 : ordinaryPi (FullData.A.row (147548 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063919) := ⟨Elkies28.K28Z035.datum678.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147548 : Fin 149155) 1063919
    Elkies28.K28Z035.datum678.translatedRoot Elkies28.K28Z035.datum679.translatedRoot Elkies28.K28Z035.datum680.translatedRoot
    Elkies28.K28Z035.datum678.exponent Elkies28.K28Z035.datum679.exponent Elkies28.K28Z035.datum680.exponent
    Elkies28.K28Z035.datum678.root Elkies28.K28Z035.datum679.root Elkies28.K28Z035.datum680.root
    83095 83096 83097
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum678 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum678 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum678 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum679 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum679 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum679 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum680 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum680 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum680 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83097, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147548) =
      [(83095, 2), (83096, 2), (83097, 2)])

/-- Fully split scalar CSR row 147549, above 1063961. -/
theorem row_147549 : ordinaryPi (FullData.A.row (147549 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063961) := ⟨Elkies28.K28Z035.datum681.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147549 : Fin 149155) 1063961
    Elkies28.K28Z035.datum681.translatedRoot Elkies28.K28Z035.datum682.translatedRoot Elkies28.K28Z035.datum683.translatedRoot
    Elkies28.K28Z035.datum681.exponent Elkies28.K28Z035.datum682.exponent Elkies28.K28Z035.datum683.exponent
    Elkies28.K28Z035.datum681.root Elkies28.K28Z035.datum682.root Elkies28.K28Z035.datum683.root
    83098 83099 83100
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum681 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum681 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum681 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum682 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum682 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum682 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum683 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum683 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum683 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83100, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147549) =
      [(83098, 2), (83099, 2), (83100, 2)])

/-- Fully split scalar CSR row 147550, above 1063963. -/
theorem row_147550 : ordinaryPi (FullData.A.row (147550 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063963) := ⟨Elkies28.K28Z035.datum684.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147550 : Fin 149155) 1063963
    Elkies28.K28Z035.datum684.translatedRoot Elkies28.K28Z035.datum685.translatedRoot Elkies28.K28Z035.datum686.translatedRoot
    Elkies28.K28Z035.datum684.exponent Elkies28.K28Z035.datum685.exponent Elkies28.K28Z035.datum686.exponent
    Elkies28.K28Z035.datum684.root Elkies28.K28Z035.datum685.root Elkies28.K28Z035.datum686.root
    83101 83102 83103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum684 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum684 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum684 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum685 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum685 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum685 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum686 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum686 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum686 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147550) =
      [(83101, 2), (83102, 2), (83103, 2)])

/-- Fully split scalar CSR row 147551, above 1063967. -/
theorem row_147551 : ordinaryPi (FullData.A.row (147551 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063967) := ⟨Elkies28.K28Z035.datum687.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147551 : Fin 149155) 1063967
    Elkies28.K28Z035.datum687.translatedRoot Elkies28.K28Z035.datum688.translatedRoot Elkies28.K28Z035.datum689.translatedRoot
    Elkies28.K28Z035.datum687.exponent Elkies28.K28Z035.datum688.exponent Elkies28.K28Z035.datum689.exponent
    Elkies28.K28Z035.datum687.root Elkies28.K28Z035.datum688.root Elkies28.K28Z035.datum689.root
    83104 83105 83106
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum687 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum687 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum687 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum688 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum688 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum688 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum689 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum689 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum689 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83106, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147551) =
      [(83104, 2), (83105, 2), (83106, 2)])

/-- Fully split scalar CSR row 147552, above 1064029. -/
theorem row_147552 : ordinaryPi (FullData.A.row (147552 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1064029) := ⟨Elkies28.K28Z035.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147552 : Fin 149155) 1064029
    Elkies28.K28Z035.datum692.translatedRoot Elkies28.K28Z035.datum693.translatedRoot Elkies28.K28Z035.datum694.translatedRoot
    Elkies28.K28Z035.datum692.exponent Elkies28.K28Z035.datum693.exponent Elkies28.K28Z035.datum694.exponent
    Elkies28.K28Z035.datum692.root Elkies28.K28Z035.datum693.root Elkies28.K28Z035.datum694.root
    83109 83110 83111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum692 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum692 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum692 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum693 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum693 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum693 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum694 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum694 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum694 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147552) =
      [(83109, 2), (83110, 2), (83111, 2)])

/-- Fully split scalar CSR row 147553, above 1064153. -/
theorem row_147553 : ordinaryPi (FullData.A.row (147553 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1064153) := ⟨Elkies28.K28Z035.datum698.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147553 : Fin 149155) 1064153
    Elkies28.K28Z035.datum698.translatedRoot Elkies28.K28Z035.datum699.translatedRoot Elkies28.K28Z035.datum700.translatedRoot
    Elkies28.K28Z035.datum698.exponent Elkies28.K28Z035.datum699.exponent Elkies28.K28Z035.datum700.exponent
    Elkies28.K28Z035.datum698.root Elkies28.K28Z035.datum699.root Elkies28.K28Z035.datum700.root
    83115 83116 83117
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum698 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum698 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum698 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum699 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum699 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum699 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum700 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum700 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum700 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83117, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147553) =
      [(83115, 2), (83116, 2), (83117, 2)])

/-- Fully split scalar CSR row 147554, above 1064263. -/
theorem row_147554 : ordinaryPi (FullData.A.row (147554 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1064263) := ⟨Elkies28.K28Z035.datum707.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147554 : Fin 149155) 1064263
    Elkies28.K28Z035.datum707.translatedRoot Elkies28.K28Z035.datum708.translatedRoot Elkies28.K28Z035.datum709.translatedRoot
    Elkies28.K28Z035.datum707.exponent Elkies28.K28Z035.datum708.exponent Elkies28.K28Z035.datum709.exponent
    Elkies28.K28Z035.datum707.root Elkies28.K28Z035.datum708.root Elkies28.K28Z035.datum709.root
    83124 83125 83126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum707 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum707 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum707 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum708 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum708 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum708 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum709 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum709 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum709 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147554) =
      [(83124, 2), (83125, 2), (83126, 2)])

/-- Fully split scalar CSR row 147555, above 1064269. -/
theorem row_147555 : ordinaryPi (FullData.A.row (147555 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1064269) := ⟨Elkies28.K28Z035.datum710.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147555 : Fin 149155) 1064269
    Elkies28.K28Z035.datum710.translatedRoot Elkies28.K28Z035.datum711.translatedRoot Elkies28.K28Z035.datum712.translatedRoot
    Elkies28.K28Z035.datum710.exponent Elkies28.K28Z035.datum711.exponent Elkies28.K28Z035.datum712.exponent
    Elkies28.K28Z035.datum710.root Elkies28.K28Z035.datum711.root Elkies28.K28Z035.datum712.root
    83127 83128 83129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum710 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum710 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum710 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum711 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum711 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum711 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum712 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum712 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum712 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147555) =
      [(83127, 2), (83128, 2), (83129, 2)])

/-- Fully split scalar CSR row 147556, above 1064359. -/
theorem row_147556 : ordinaryPi (FullData.A.row (147556 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1064359) := ⟨Elkies28.K28Z035.datum717.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147556 : Fin 149155) 1064359
    Elkies28.K28Z035.datum717.translatedRoot Elkies28.K28Z035.datum718.translatedRoot Elkies28.K28Z035.datum719.translatedRoot
    Elkies28.K28Z035.datum717.exponent Elkies28.K28Z035.datum718.exponent Elkies28.K28Z035.datum719.exponent
    Elkies28.K28Z035.datum717.root Elkies28.K28Z035.datum718.root Elkies28.K28Z035.datum719.root
    83134 83135 83136
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum717 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum717 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum717 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum718 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum718 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum718 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum719 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum719 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum719 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83136, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147556) =
      [(83134, 2), (83135, 2), (83136, 2)])

/-- Fully split scalar CSR row 147557, above 1064977. -/
theorem row_147557 : ordinaryPi (FullData.A.row (147557 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1064977) := ⟨Elkies28.K28Z035.datum744.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147557 : Fin 149155) 1064977
    Elkies28.K28Z035.datum744.translatedRoot Elkies28.K28Z035.datum745.translatedRoot Elkies28.K28Z035.datum746.translatedRoot
    Elkies28.K28Z035.datum744.exponent Elkies28.K28Z035.datum745.exponent Elkies28.K28Z035.datum746.exponent
    Elkies28.K28Z035.datum744.root Elkies28.K28Z035.datum745.root Elkies28.K28Z035.datum746.root
    83161 83162 83163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum744 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum744 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum744 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum745 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum745 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum745 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum746 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum746 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum746 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147557) =
      [(83161, 2), (83162, 2), (83163, 2)])

/-- Fully split scalar CSR row 147558, above 1065011. -/
theorem row_147558 : ordinaryPi (FullData.A.row (147558 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065011) := ⟨Elkies28.K28Z035.datum748.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147558 : Fin 149155) 1065011
    Elkies28.K28Z035.datum748.translatedRoot Elkies28.K28Z035.datum749.translatedRoot Elkies28.K28Z035.datum750.translatedRoot
    Elkies28.K28Z035.datum748.exponent Elkies28.K28Z035.datum749.exponent Elkies28.K28Z035.datum750.exponent
    Elkies28.K28Z035.datum748.root Elkies28.K28Z035.datum749.root Elkies28.K28Z035.datum750.root
    83165 83166 83167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum748 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum748 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum748 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum749 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum749 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum749 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum750 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum750 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum750 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147558) =
      [(83165, 2), (83166, 2), (83167, 2)])

/-- Fully split scalar CSR row 147559, above 1065073. -/
theorem row_147559 : ordinaryPi (FullData.A.row (147559 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065073) := ⟨Elkies28.K28Z035.datum756.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147559 : Fin 149155) 1065073
    Elkies28.K28Z035.datum756.translatedRoot Elkies28.K28Z035.datum757.translatedRoot Elkies28.K28Z035.datum758.translatedRoot
    Elkies28.K28Z035.datum756.exponent Elkies28.K28Z035.datum757.exponent Elkies28.K28Z035.datum758.exponent
    Elkies28.K28Z035.datum756.root Elkies28.K28Z035.datum757.root Elkies28.K28Z035.datum758.root
    83173 83174 83175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum756 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum756 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum756 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum757 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum757 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum757 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum758 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum758 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum758 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147559) =
      [(83173, 2), (83174, 2), (83175, 2)])

/-- Fully split scalar CSR row 147560, above 1065137. -/
theorem row_147560 : ordinaryPi (FullData.A.row (147560 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065137) := ⟨Elkies28.K28Z035.datum763.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147560 : Fin 149155) 1065137
    Elkies28.K28Z035.datum763.translatedRoot Elkies28.K28Z035.datum764.translatedRoot Elkies28.K28Z035.datum765.translatedRoot
    Elkies28.K28Z035.datum763.exponent Elkies28.K28Z035.datum764.exponent Elkies28.K28Z035.datum765.exponent
    Elkies28.K28Z035.datum763.root Elkies28.K28Z035.datum764.root Elkies28.K28Z035.datum765.root
    83180 83181 83182
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum763 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum763 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum763 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum764 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum764 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum764 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum765 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum765 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum765 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83182, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147560) =
      [(83180, 2), (83181, 2), (83182, 2)])

/-- Fully split scalar CSR row 147561, above 1065173. -/
theorem row_147561 : ordinaryPi (FullData.A.row (147561 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065173) := ⟨Elkies28.K28Z035.datum766.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147561 : Fin 149155) 1065173
    Elkies28.K28Z035.datum766.translatedRoot Elkies28.K28Z035.datum767.translatedRoot Elkies28.K28Z035.datum768.translatedRoot
    Elkies28.K28Z035.datum766.exponent Elkies28.K28Z035.datum767.exponent Elkies28.K28Z035.datum768.exponent
    Elkies28.K28Z035.datum766.root Elkies28.K28Z035.datum767.root Elkies28.K28Z035.datum768.root
    83183 83184 83185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum766 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum766 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum766 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum767 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum767 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum767 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum768 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum768 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum768 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147561) =
      [(83183, 2), (83184, 2), (83185, 2)])

/-- Fully split scalar CSR row 147562, above 1065217. -/
theorem row_147562 : ordinaryPi (FullData.A.row (147562 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065217) := ⟨Elkies28.K28Z035.datum769.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147562 : Fin 149155) 1065217
    Elkies28.K28Z035.datum769.translatedRoot Elkies28.K28Z035.datum770.translatedRoot Elkies28.K28Z035.datum771.translatedRoot
    Elkies28.K28Z035.datum769.exponent Elkies28.K28Z035.datum770.exponent Elkies28.K28Z035.datum771.exponent
    Elkies28.K28Z035.datum769.root Elkies28.K28Z035.datum770.root Elkies28.K28Z035.datum771.root
    83186 83187 83188
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum769 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum769 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum769 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum770 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum770 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum770 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum771 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum771 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum771 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83188, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147562) =
      [(83186, 2), (83187, 2), (83188, 2)])

/-- Fully split scalar CSR row 147563, above 1065263. -/
theorem row_147563 : ordinaryPi (FullData.A.row (147563 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065263) := ⟨Elkies28.K28Z035.datum772.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147563 : Fin 149155) 1065263
    Elkies28.K28Z035.datum772.translatedRoot Elkies28.K28Z035.datum773.translatedRoot Elkies28.K28Z035.datum774.translatedRoot
    Elkies28.K28Z035.datum772.exponent Elkies28.K28Z035.datum773.exponent Elkies28.K28Z035.datum774.exponent
    Elkies28.K28Z035.datum772.root Elkies28.K28Z035.datum773.root Elkies28.K28Z035.datum774.root
    83189 83190 83191
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum772 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum772 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum772 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum773 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum773 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum773 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum774 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum774 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum774 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83191, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147563) =
      [(83189, 2), (83190, 2), (83191, 2)])

/-- Fully split scalar CSR row 147564, above 1065307. -/
theorem row_147564 : ordinaryPi (FullData.A.row (147564 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065307) := ⟨Elkies28.K28Z035.datum778.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147564 : Fin 149155) 1065307
    Elkies28.K28Z035.datum778.translatedRoot Elkies28.K28Z035.datum779.translatedRoot Elkies28.K28Z035.datum780.translatedRoot
    Elkies28.K28Z035.datum778.exponent Elkies28.K28Z035.datum779.exponent Elkies28.K28Z035.datum780.exponent
    Elkies28.K28Z035.datum778.root Elkies28.K28Z035.datum779.root Elkies28.K28Z035.datum780.root
    83195 83196 83197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum778 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum778 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum778 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum779 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum779 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum779 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum780 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum780 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum780 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147564) =
      [(83195, 2), (83196, 2), (83197, 2)])

/-- Fully split scalar CSR row 147565, above 1065313. -/
theorem row_147565 : ordinaryPi (FullData.A.row (147565 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065313) := ⟨Elkies28.K28Z035.datum781.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147565 : Fin 149155) 1065313
    Elkies28.K28Z035.datum781.translatedRoot Elkies28.K28Z035.datum782.translatedRoot Elkies28.K28Z035.datum783.translatedRoot
    Elkies28.K28Z035.datum781.exponent Elkies28.K28Z035.datum782.exponent Elkies28.K28Z035.datum783.exponent
    Elkies28.K28Z035.datum781.root Elkies28.K28Z035.datum782.root Elkies28.K28Z035.datum783.root
    83198 83199 83200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum781 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum781 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum781 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum782 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum782 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum782 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum783 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum783 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum783 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147565) =
      [(83198, 2), (83199, 2), (83200, 2)])

/-- Fully split scalar CSR row 147566, above 1065469. -/
theorem row_147566 : ordinaryPi (FullData.A.row (147566 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065469) := ⟨Elkies28.K28Z035.datum788.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147566 : Fin 149155) 1065469
    Elkies28.K28Z035.datum788.translatedRoot Elkies28.K28Z035.datum789.translatedRoot Elkies28.K28Z035.datum790.translatedRoot
    Elkies28.K28Z035.datum788.exponent Elkies28.K28Z035.datum789.exponent Elkies28.K28Z035.datum790.exponent
    Elkies28.K28Z035.datum788.root Elkies28.K28Z035.datum789.root Elkies28.K28Z035.datum790.root
    83205 83206 83207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum788 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum788 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum788 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum789 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum789 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum789 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum790 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum790 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum790 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147566) =
      [(83205, 2), (83206, 2), (83207, 2)])

/-- Fully split scalar CSR row 147567, above 1065511. -/
theorem row_147567 : ordinaryPi (FullData.A.row (147567 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065511) := ⟨Elkies28.K28Z035.datum792.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147567 : Fin 149155) 1065511
    Elkies28.K28Z035.datum792.translatedRoot Elkies28.K28Z035.datum793.translatedRoot Elkies28.K28Z035.datum794.translatedRoot
    Elkies28.K28Z035.datum792.exponent Elkies28.K28Z035.datum793.exponent Elkies28.K28Z035.datum794.exponent
    Elkies28.K28Z035.datum792.root Elkies28.K28Z035.datum793.root Elkies28.K28Z035.datum794.root
    83209 83210 83211
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum792 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum792 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum792 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum793 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum793 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum793 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum794 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum794 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum794 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83211, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147567) =
      [(83209, 2), (83210, 2), (83211, 2)])

/-- Fully split scalar CSR row 147568, above 1065557. -/
theorem row_147568 : ordinaryPi (FullData.A.row (147568 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065557) := ⟨Elkies28.K28Z035.datum797.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147568 : Fin 149155) 1065557
    Elkies28.K28Z035.datum797.translatedRoot Elkies28.K28Z035.datum798.translatedRoot Elkies28.K28Z035.datum799.translatedRoot
    Elkies28.K28Z035.datum797.exponent Elkies28.K28Z035.datum798.exponent Elkies28.K28Z035.datum799.exponent
    Elkies28.K28Z035.datum797.root Elkies28.K28Z035.datum798.root Elkies28.K28Z035.datum799.root
    83214 83215 83216
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum797 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum797 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum797 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum798 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum798 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum798 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum799 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum799 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum799 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83216, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147568) =
      [(83214, 2), (83215, 2), (83216, 2)])

/-- Fully split scalar CSR row 147569, above 1065569. -/
theorem row_147569 : ordinaryPi (FullData.A.row (147569 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065569) := ⟨Elkies28.K28Z035.datum800.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147569 : Fin 149155) 1065569
    Elkies28.K28Z035.datum800.translatedRoot Elkies28.K28Z035.datum801.translatedRoot Elkies28.K28Z035.datum802.translatedRoot
    Elkies28.K28Z035.datum800.exponent Elkies28.K28Z035.datum801.exponent Elkies28.K28Z035.datum802.exponent
    Elkies28.K28Z035.datum800.root Elkies28.K28Z035.datum801.root Elkies28.K28Z035.datum802.root
    83217 83218 83219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum800 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum800 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum800 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum801 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum801 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum801 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum802 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum802 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum802 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147569) =
      [(83217, 2), (83218, 2), (83219, 2)])

/-- Fully split scalar CSR row 147570, above 1065629. -/
theorem row_147570 : ordinaryPi (FullData.A.row (147570 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065629) := ⟨Elkies28.K28Z035.datum804.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147570 : Fin 149155) 1065629
    Elkies28.K28Z035.datum804.translatedRoot Elkies28.K28Z035.datum805.translatedRoot Elkies28.K28Z035.datum806.translatedRoot
    Elkies28.K28Z035.datum804.exponent Elkies28.K28Z035.datum805.exponent Elkies28.K28Z035.datum806.exponent
    Elkies28.K28Z035.datum804.root Elkies28.K28Z035.datum805.root Elkies28.K28Z035.datum806.root
    83221 83222 83223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum804 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum804 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum804 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum805 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum805 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum805 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum806 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum806 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum806 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147570) =
      [(83221, 2), (83222, 2), (83223, 2)])

/-- Fully split scalar CSR row 147571, above 1065677. -/
theorem row_147571 : ordinaryPi (FullData.A.row (147571 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065677) := ⟨Elkies28.K28Z035.datum808.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147571 : Fin 149155) 1065677
    Elkies28.K28Z035.datum808.translatedRoot Elkies28.K28Z035.datum809.translatedRoot Elkies28.K28Z035.datum810.translatedRoot
    Elkies28.K28Z035.datum808.exponent Elkies28.K28Z035.datum809.exponent Elkies28.K28Z035.datum810.exponent
    Elkies28.K28Z035.datum808.root Elkies28.K28Z035.datum809.root Elkies28.K28Z035.datum810.root
    83225 83226 83227
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum808 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum808 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum808 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum809 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum809 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum809 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum810 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum810 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum810 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83227, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147571) =
      [(83225, 2), (83226, 2), (83227, 2)])

/-- Fully split scalar CSR row 147572, above 1065791. -/
theorem row_147572 : ordinaryPi (FullData.A.row (147572 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065791) := ⟨Elkies28.K28Z035.datum814.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147572 : Fin 149155) 1065791
    Elkies28.K28Z035.datum814.translatedRoot Elkies28.K28Z035.datum815.translatedRoot Elkies28.K28Z035.datum816.translatedRoot
    Elkies28.K28Z035.datum814.exponent Elkies28.K28Z035.datum815.exponent Elkies28.K28Z035.datum816.exponent
    Elkies28.K28Z035.datum814.root Elkies28.K28Z035.datum815.root Elkies28.K28Z035.datum816.root
    83231 83232 83233
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum814 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum814 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum814 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum815 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum815 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum815 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum816 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum816 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum816 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83233, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147572) =
      [(83231, 2), (83232, 2), (83233, 2)])

/-- Fully split scalar CSR row 147573, above 1065851. -/
theorem row_147573 : ordinaryPi (FullData.A.row (147573 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065851) := ⟨Elkies28.K28Z035.datum823.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147573 : Fin 149155) 1065851
    Elkies28.K28Z035.datum823.translatedRoot Elkies28.K28Z035.datum824.translatedRoot Elkies28.K28Z035.datum825.translatedRoot
    Elkies28.K28Z035.datum823.exponent Elkies28.K28Z035.datum824.exponent Elkies28.K28Z035.datum825.exponent
    Elkies28.K28Z035.datum823.root Elkies28.K28Z035.datum824.root Elkies28.K28Z035.datum825.root
    83240 83241 83242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum823 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum823 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum823 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum824 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum824 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum824 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum825 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum825 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum825 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147573) =
      [(83240, 2), (83241, 2), (83242, 2)])

/-- Fully split scalar CSR row 147574, above 1065893. -/
theorem row_147574 : ordinaryPi (FullData.A.row (147574 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065893) := ⟨Elkies28.K28Z035.datum826.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147574 : Fin 149155) 1065893
    Elkies28.K28Z035.datum826.translatedRoot Elkies28.K28Z035.datum827.translatedRoot Elkies28.K28Z035.datum828.translatedRoot
    Elkies28.K28Z035.datum826.exponent Elkies28.K28Z035.datum827.exponent Elkies28.K28Z035.datum828.exponent
    Elkies28.K28Z035.datum826.root Elkies28.K28Z035.datum827.root Elkies28.K28Z035.datum828.root
    83243 83244 83245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum826 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum826 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum826 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum827 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum827 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum827 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum828 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum828 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum828 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147574) =
      [(83243, 2), (83244, 2), (83245, 2)])

/-- Fully split scalar CSR row 147575, above 1065949. -/
theorem row_147575 : ordinaryPi (FullData.A.row (147575 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065949) := ⟨Elkies28.K28Z035.datum832.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147575 : Fin 149155) 1065949
    Elkies28.K28Z035.datum832.translatedRoot Elkies28.K28Z035.datum833.translatedRoot Elkies28.K28Z035.datum834.translatedRoot
    Elkies28.K28Z035.datum832.exponent Elkies28.K28Z035.datum833.exponent Elkies28.K28Z035.datum834.exponent
    Elkies28.K28Z035.datum832.root Elkies28.K28Z035.datum833.root Elkies28.K28Z035.datum834.root
    83249 83250 83251
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum832 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum832 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum832 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum833 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum833 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum833 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum834 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum834 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum834 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83251, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147575) =
      [(83249, 2), (83250, 2), (83251, 2)])

/-- Fully split scalar CSR row 147576, above 1065979. -/
theorem row_147576 : ordinaryPi (FullData.A.row (147576 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1065979) := ⟨Elkies28.K28Z035.datum836.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147576 : Fin 149155) 1065979
    Elkies28.K28Z035.datum836.translatedRoot Elkies28.K28Z035.datum837.translatedRoot Elkies28.K28Z035.datum838.translatedRoot
    Elkies28.K28Z035.datum836.exponent Elkies28.K28Z035.datum837.exponent Elkies28.K28Z035.datum838.exponent
    Elkies28.K28Z035.datum836.root Elkies28.K28Z035.datum837.root Elkies28.K28Z035.datum838.root
    83253 83254 83255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum836 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum836 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum836 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum837 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum837 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum837 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum838 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum838 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum838 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147576) =
      [(83253, 2), (83254, 2), (83255, 2)])

/-- Fully split scalar CSR row 147577, above 1066111. -/
theorem row_147577 : ordinaryPi (FullData.A.row (147577 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1066111) := ⟨Elkies28.K28Z035.datum843.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147577 : Fin 149155) 1066111
    Elkies28.K28Z035.datum843.translatedRoot Elkies28.K28Z035.datum844.translatedRoot Elkies28.K28Z035.datum845.translatedRoot
    Elkies28.K28Z035.datum843.exponent Elkies28.K28Z035.datum844.exponent Elkies28.K28Z035.datum845.exponent
    Elkies28.K28Z035.datum843.root Elkies28.K28Z035.datum844.root Elkies28.K28Z035.datum845.root
    83260 83261 83262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum843 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum843 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum843 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum844 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum844 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum844 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum845 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum845 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum845 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147577) =
      [(83260, 2), (83261, 2), (83262, 2)])

/-- Fully split scalar CSR row 147578, above 1066141. -/
theorem row_147578 : ordinaryPi (FullData.A.row (147578 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1066141) := ⟨Elkies28.K28Z035.datum847.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147578 : Fin 149155) 1066141
    Elkies28.K28Z035.datum847.translatedRoot Elkies28.K28Z035.datum848.translatedRoot Elkies28.K28Z035.datum849.translatedRoot
    Elkies28.K28Z035.datum847.exponent Elkies28.K28Z035.datum848.exponent Elkies28.K28Z035.datum849.exponent
    Elkies28.K28Z035.datum847.root Elkies28.K28Z035.datum848.root Elkies28.K28Z035.datum849.root
    83264 83265 83266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum847 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum847 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum847 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum848 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum848 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum848 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum849 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum849 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum849 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147578) =
      [(83264, 2), (83265, 2), (83266, 2)])

/-- Fully split scalar CSR row 147579, above 1066157. -/
theorem row_147579 : ordinaryPi (FullData.A.row (147579 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1066157) := ⟨Elkies28.K28Z035.datum850.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147579 : Fin 149155) 1066157
    Elkies28.K28Z035.datum850.translatedRoot Elkies28.K28Z035.datum851.translatedRoot Elkies28.K28Z035.datum852.translatedRoot
    Elkies28.K28Z035.datum850.exponent Elkies28.K28Z035.datum851.exponent Elkies28.K28Z035.datum852.exponent
    Elkies28.K28Z035.datum850.root Elkies28.K28Z035.datum851.root Elkies28.K28Z035.datum852.root
    83267 83268 83269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum850 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum850 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum850 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum851 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum851 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum851 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum852 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum852 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum852 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147579) =
      [(83267, 2), (83268, 2), (83269, 2)])

/-- Fully split scalar CSR row 147580, above 1066231. -/
theorem row_147580 : ordinaryPi (FullData.A.row (147580 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1066231) := ⟨Elkies28.K28Z035.datum855.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147580 : Fin 149155) 1066231
    Elkies28.K28Z035.datum855.translatedRoot Elkies28.K28Z035.datum856.translatedRoot Elkies28.K28Z035.datum857.translatedRoot
    Elkies28.K28Z035.datum855.exponent Elkies28.K28Z035.datum856.exponent Elkies28.K28Z035.datum857.exponent
    Elkies28.K28Z035.datum855.root Elkies28.K28Z035.datum856.root Elkies28.K28Z035.datum857.root
    83272 83273 83274
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum855 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum855 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum855 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum856 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum856 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum856 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum857 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum857 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum857 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83274, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147580) =
      [(83272, 2), (83273, 2), (83274, 2)])

/-- Fully split scalar CSR row 147581, above 1066327. -/
theorem row_147581 : ordinaryPi (FullData.A.row (147581 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1066327) := ⟨Elkies28.K28Z035.datum864.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147581 : Fin 149155) 1066327
    Elkies28.K28Z035.datum864.translatedRoot Elkies28.K28Z035.datum865.translatedRoot Elkies28.K28Z035.datum866.translatedRoot
    Elkies28.K28Z035.datum864.exponent Elkies28.K28Z035.datum865.exponent Elkies28.K28Z035.datum866.exponent
    Elkies28.K28Z035.datum864.root Elkies28.K28Z035.datum865.root Elkies28.K28Z035.datum866.root
    83281 83282 83283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum864 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum864 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum864 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum865 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum865 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum865 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum866 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum866 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum866 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147581) =
      [(83281, 2), (83282, 2), (83283, 2)])

/-- Fully split scalar CSR row 147582, above 1066523. -/
theorem row_147582 : ordinaryPi (FullData.A.row (147582 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1066523) := ⟨Elkies28.K28Z035.datum875.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147582 : Fin 149155) 1066523
    Elkies28.K28Z035.datum875.translatedRoot Elkies28.K28Z035.datum876.translatedRoot Elkies28.K28Z035.datum877.translatedRoot
    Elkies28.K28Z035.datum875.exponent Elkies28.K28Z035.datum876.exponent Elkies28.K28Z035.datum877.exponent
    Elkies28.K28Z035.datum875.root Elkies28.K28Z035.datum876.root Elkies28.K28Z035.datum877.root
    83292 83293 83294
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum875 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum875 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum875 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum876 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum876 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum876 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum877 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum877 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum877 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83294, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147582) =
      [(83292, 2), (83293, 2), (83294, 2)])

/-- Fully split scalar CSR row 147583, above 1066577. -/
theorem row_147583 : ordinaryPi (FullData.A.row (147583 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1066577) := ⟨Elkies28.K28Z035.datum879.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147583 : Fin 149155) 1066577
    Elkies28.K28Z035.datum879.translatedRoot Elkies28.K28Z035.datum880.translatedRoot Elkies28.K28Z035.datum881.translatedRoot
    Elkies28.K28Z035.datum879.exponent Elkies28.K28Z035.datum880.exponent Elkies28.K28Z035.datum881.exponent
    Elkies28.K28Z035.datum879.root Elkies28.K28Z035.datum880.root Elkies28.K28Z035.datum881.root
    83296 83297 83298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum879 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum879 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum879 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum880 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum880 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum880 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum881 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum881 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum881 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147583) =
      [(83296, 2), (83297, 2), (83298, 2)])

/-- Fully split scalar CSR row 147584, above 1066619. -/
theorem row_147584 : ordinaryPi (FullData.A.row (147584 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1066619) := ⟨Elkies28.K28Z035.datum882.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147584 : Fin 149155) 1066619
    Elkies28.K28Z035.datum882.translatedRoot Elkies28.K28Z035.datum883.translatedRoot Elkies28.K28Z035.datum884.translatedRoot
    Elkies28.K28Z035.datum882.exponent Elkies28.K28Z035.datum883.exponent Elkies28.K28Z035.datum884.exponent
    Elkies28.K28Z035.datum882.root Elkies28.K28Z035.datum883.root Elkies28.K28Z035.datum884.root
    83299 83300 83301
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum882 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum882 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum882 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum883 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum883 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum883 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum884 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum884 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum884 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83301, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147584) =
      [(83299, 2), (83300, 2), (83301, 2)])

/-- Fully split scalar CSR row 147585, above 1066651. -/
theorem row_147585 : ordinaryPi (FullData.A.row (147585 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1066651) := ⟨Elkies28.K28Z035.datum887.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147585 : Fin 149155) 1066651
    Elkies28.K28Z035.datum887.translatedRoot Elkies28.K28Z035.datum888.translatedRoot Elkies28.K28Z035.datum889.translatedRoot
    Elkies28.K28Z035.datum887.exponent Elkies28.K28Z035.datum888.exponent Elkies28.K28Z035.datum889.exponent
    Elkies28.K28Z035.datum887.root Elkies28.K28Z035.datum888.root Elkies28.K28Z035.datum889.root
    83304 83305 83306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum887 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum887 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum887 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum888 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum888 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum888 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum889 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum889 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum889 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147585) =
      [(83304, 2), (83305, 2), (83306, 2)])

/-- Fully split scalar CSR row 147586, above 1066721. -/
theorem row_147586 : ordinaryPi (FullData.A.row (147586 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1066721) := ⟨Elkies28.K28Z035.datum891.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147586 : Fin 149155) 1066721
    Elkies28.K28Z035.datum891.translatedRoot Elkies28.K28Z035.datum892.translatedRoot Elkies28.K28Z035.datum893.translatedRoot
    Elkies28.K28Z035.datum891.exponent Elkies28.K28Z035.datum892.exponent Elkies28.K28Z035.datum893.exponent
    Elkies28.K28Z035.datum891.root Elkies28.K28Z035.datum892.root Elkies28.K28Z035.datum893.root
    83308 83309 83310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum891 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum891 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum891 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum892 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum892 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum892 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum893 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum893 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum893 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147586) =
      [(83308, 2), (83309, 2), (83310, 2)])

/-- Fully split scalar CSR row 147587, above 1066757. -/
theorem row_147587 : ordinaryPi (FullData.A.row (147587 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1066757) := ⟨Elkies28.K28Z035.datum895.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147587 : Fin 149155) 1066757
    Elkies28.K28Z035.datum895.translatedRoot Elkies28.K28Z035.datum896.translatedRoot Elkies28.K28Z035.datum897.translatedRoot
    Elkies28.K28Z035.datum895.exponent Elkies28.K28Z035.datum896.exponent Elkies28.K28Z035.datum897.exponent
    Elkies28.K28Z035.datum895.root Elkies28.K28Z035.datum896.root Elkies28.K28Z035.datum897.root
    83312 83313 83314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum895 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum895 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum895 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum896 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum896 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum896 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum897 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum897 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum897 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147587) =
      [(83312, 2), (83313, 2), (83314, 2)])

/-- Fully split scalar CSR row 147588, above 1066777. -/
theorem row_147588 : ordinaryPi (FullData.A.row (147588 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1066777) := ⟨Elkies28.K28Z035.datum898.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147588 : Fin 149155) 1066777
    Elkies28.K28Z035.datum898.translatedRoot Elkies28.K28Z035.datum899.translatedRoot Elkies28.K28Z035.datum900.translatedRoot
    Elkies28.K28Z035.datum898.exponent Elkies28.K28Z035.datum899.exponent Elkies28.K28Z035.datum900.exponent
    Elkies28.K28Z035.datum898.root Elkies28.K28Z035.datum899.root Elkies28.K28Z035.datum900.root
    83315 83316 83317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum898 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum898 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum898 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum899 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum899 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum899 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum900 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum900 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum900 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147588) =
      [(83315, 2), (83316, 2), (83317, 2)])

/-- Fully split scalar CSR row 147589, above 1066889. -/
theorem row_147589 : ordinaryPi (FullData.A.row (147589 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1066889) := ⟨Elkies28.K28Z035.datum905.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147589 : Fin 149155) 1066889
    Elkies28.K28Z035.datum905.translatedRoot Elkies28.K28Z035.datum906.translatedRoot Elkies28.K28Z035.datum907.translatedRoot
    Elkies28.K28Z035.datum905.exponent Elkies28.K28Z035.datum906.exponent Elkies28.K28Z035.datum907.exponent
    Elkies28.K28Z035.datum905.root Elkies28.K28Z035.datum906.root Elkies28.K28Z035.datum907.root
    83322 83323 83324
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum905 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum905 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum905 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum906 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum906 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum906 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum907 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum907 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum907 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83324, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147589) =
      [(83322, 2), (83323, 2), (83324, 2)])

/-- Fully split scalar CSR row 147590, above 1067159. -/
theorem row_147590 : ordinaryPi (FullData.A.row (147590 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1067159) := ⟨Elkies28.K28Z035.datum922.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147590 : Fin 149155) 1067159
    Elkies28.K28Z035.datum922.translatedRoot Elkies28.K28Z035.datum923.translatedRoot Elkies28.K28Z035.datum924.translatedRoot
    Elkies28.K28Z035.datum922.exponent Elkies28.K28Z035.datum923.exponent Elkies28.K28Z035.datum924.exponent
    Elkies28.K28Z035.datum922.root Elkies28.K28Z035.datum923.root Elkies28.K28Z035.datum924.root
    83339 83340 83341
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum922 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum922 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum922 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum923 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum923 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum923 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum924 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum924 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum924 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83341, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147590) =
      [(83339, 2), (83340, 2), (83341, 2)])

/-- Fully split scalar CSR row 147591, above 1067293. -/
theorem row_147591 : ordinaryPi (FullData.A.row (147591 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1067293) := ⟨Elkies28.K28Z035.datum928.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147591 : Fin 149155) 1067293
    Elkies28.K28Z035.datum928.translatedRoot Elkies28.K28Z035.datum929.translatedRoot Elkies28.K28Z035.datum930.translatedRoot
    Elkies28.K28Z035.datum928.exponent Elkies28.K28Z035.datum929.exponent Elkies28.K28Z035.datum930.exponent
    Elkies28.K28Z035.datum928.root Elkies28.K28Z035.datum929.root Elkies28.K28Z035.datum930.root
    83345 83346 83347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum928 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum928 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum928 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum929 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum929 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum929 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum930 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum930 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum930 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147591) =
      [(83345, 2), (83346, 2), (83347, 2)])

/-- Fully split scalar CSR row 147592, above 1067471. -/
theorem row_147592 : ordinaryPi (FullData.A.row (147592 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1067471) := ⟨Elkies28.K28Z035.datum942.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147592 : Fin 149155) 1067471
    Elkies28.K28Z035.datum942.translatedRoot Elkies28.K28Z035.datum943.translatedRoot Elkies28.K28Z035.datum944.translatedRoot
    Elkies28.K28Z035.datum942.exponent Elkies28.K28Z035.datum943.exponent Elkies28.K28Z035.datum944.exponent
    Elkies28.K28Z035.datum942.root Elkies28.K28Z035.datum943.root Elkies28.K28Z035.datum944.root
    83359 83360 83361
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum942 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum942 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum942 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum943 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum943 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum943 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum944 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum944 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum944 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83361, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147592) =
      [(83359, 2), (83360, 2), (83361, 2)])

/-- Fully split scalar CSR row 147593, above 1067611. -/
theorem row_147593 : ordinaryPi (FullData.A.row (147593 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1067611) := ⟨Elkies28.K28Z035.datum952.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147593 : Fin 149155) 1067611
    Elkies28.K28Z035.datum952.translatedRoot Elkies28.K28Z035.datum953.translatedRoot Elkies28.K28Z035.datum954.translatedRoot
    Elkies28.K28Z035.datum952.exponent Elkies28.K28Z035.datum953.exponent Elkies28.K28Z035.datum954.exponent
    Elkies28.K28Z035.datum952.root Elkies28.K28Z035.datum953.root Elkies28.K28Z035.datum954.root
    83369 83370 83371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum952 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum952 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum952 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum953 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum953 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum953 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum954 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum954 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum954 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147593) =
      [(83369, 2), (83370, 2), (83371, 2)])

/-- Fully split scalar CSR row 147594, above 1067639. -/
theorem row_147594 : ordinaryPi (FullData.A.row (147594 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1067639) := ⟨Elkies28.K28Z035.datum956.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147594 : Fin 149155) 1067639
    Elkies28.K28Z035.datum956.translatedRoot Elkies28.K28Z035.datum957.translatedRoot Elkies28.K28Z035.datum958.translatedRoot
    Elkies28.K28Z035.datum956.exponent Elkies28.K28Z035.datum957.exponent Elkies28.K28Z035.datum958.exponent
    Elkies28.K28Z035.datum956.root Elkies28.K28Z035.datum957.root Elkies28.K28Z035.datum958.root
    83373 83374 83375
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum956 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum956 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum956 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum957 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum957 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum957 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum958 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum958 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum958 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83375, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147594) =
      [(83373, 2), (83374, 2), (83375, 2)])

/-- Fully split scalar CSR row 147595, above 1067669. -/
theorem row_147595 : ordinaryPi (FullData.A.row (147595 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1067669) := ⟨Elkies28.K28Z035.datum959.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147595 : Fin 149155) 1067669
    Elkies28.K28Z035.datum959.translatedRoot Elkies28.K28Z035.datum960.translatedRoot Elkies28.K28Z035.datum961.translatedRoot
    Elkies28.K28Z035.datum959.exponent Elkies28.K28Z035.datum960.exponent Elkies28.K28Z035.datum961.exponent
    Elkies28.K28Z035.datum959.root Elkies28.K28Z035.datum960.root Elkies28.K28Z035.datum961.root
    83376 83377 83378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum959 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum959 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum959 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum960 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum960 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum960 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum961 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum961 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum961 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147595) =
      [(83376, 2), (83377, 2), (83378, 2)])

/-- Fully split scalar CSR row 147596, above 1067837. -/
theorem row_147596 : ordinaryPi (FullData.A.row (147596 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1067837) := ⟨Elkies28.K28Z035.datum967.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147596 : Fin 149155) 1067837
    Elkies28.K28Z035.datum967.translatedRoot Elkies28.K28Z035.datum968.translatedRoot Elkies28.K28Z035.datum969.translatedRoot
    Elkies28.K28Z035.datum967.exponent Elkies28.K28Z035.datum968.exponent Elkies28.K28Z035.datum969.exponent
    Elkies28.K28Z035.datum967.root Elkies28.K28Z035.datum968.root Elkies28.K28Z035.datum969.root
    83384 83385 83386
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum967 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum967 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum967 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum968 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum968 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum968 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum969 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum969 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum969 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83386, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147596) =
      [(83384, 2), (83385, 2), (83386, 2)])

/-- Fully split scalar CSR row 147597, above 1068247. -/
theorem row_147597 : ordinaryPi (FullData.A.row (147597 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1068247) := ⟨Elkies28.K28Z035.datum981.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147597 : Fin 149155) 1068247
    Elkies28.K28Z035.datum981.translatedRoot Elkies28.K28Z035.datum982.translatedRoot Elkies28.K28Z035.datum983.translatedRoot
    Elkies28.K28Z035.datum981.exponent Elkies28.K28Z035.datum982.exponent Elkies28.K28Z035.datum983.exponent
    Elkies28.K28Z035.datum981.root Elkies28.K28Z035.datum982.root Elkies28.K28Z035.datum983.root
    83398 83399 83400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum981 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum981 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum981 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum982 ∈ Elkies28.K28C416.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum982 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum982 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum983 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum983 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum983 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147597) =
      [(83398, 2), (83399, 2), (83400, 2)])

/-- Fully split scalar CSR row 147598, above 1068329. -/
theorem row_147598 : ordinaryPi (FullData.A.row (147598 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1068329) := ⟨Elkies28.K28Z035.datum989.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147598 : Fin 149155) 1068329
    Elkies28.K28Z035.datum989.translatedRoot Elkies28.K28Z035.datum990.translatedRoot Elkies28.K28Z035.datum991.translatedRoot
    Elkies28.K28Z035.datum989.exponent Elkies28.K28Z035.datum990.exponent Elkies28.K28Z035.datum991.exponent
    Elkies28.K28Z035.datum989.root Elkies28.K28Z035.datum990.root Elkies28.K28Z035.datum991.root
    83406 83407 83408
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum989 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum989 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum989 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum990 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum990 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum990 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum991 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum991 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum991 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83408, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147598) =
      [(83406, 2), (83407, 2), (83408, 2)])

/-- Fully split scalar CSR row 147599, above 1068497. -/
theorem row_147599 : ordinaryPi (FullData.A.row (147599 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1068497) := ⟨Elkies28.K28Z035.datum996.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147599 : Fin 149155) 1068497
    Elkies28.K28Z035.datum996.translatedRoot Elkies28.K28Z035.datum997.translatedRoot Elkies28.K28Z035.datum998.translatedRoot
    Elkies28.K28Z035.datum996.exponent Elkies28.K28Z035.datum997.exponent Elkies28.K28Z035.datum998.exponent
    Elkies28.K28Z035.datum996.root Elkies28.K28Z035.datum997.root Elkies28.K28Z035.datum998.root
    83413 83414 83415
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum996 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum996 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum996 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum997 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum997 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum997 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum998 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum998 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum998 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83415, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147599) =
      [(83413, 2), (83414, 2), (83415, 2)])

/-- Fully split scalar CSR row 147600, above 1068499. -/
theorem row_147600 : ordinaryPi (FullData.A.row (147600 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1068499) := ⟨Elkies28.K28Z035.datum999.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147600 : Fin 149155) 1068499
    Elkies28.K28Z035.datum999.translatedRoot Elkies28.K28Z036.datum000.translatedRoot Elkies28.K28Z036.datum001.translatedRoot
    Elkies28.K28Z035.datum999.exponent Elkies28.K28Z036.datum000.exponent Elkies28.K28Z036.datum001.exponent
    Elkies28.K28Z035.datum999.root Elkies28.K28Z036.datum000.root Elkies28.K28Z036.datum001.root
    83416 83417 83418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum999 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum999 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum999 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum000 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum000 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum000 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum001 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum001 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum001 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147600) =
      [(83416, 2), (83417, 2), (83418, 2)])

/-- Fully split scalar CSR row 147601, above 1068631. -/
theorem row_147601 : ordinaryPi (FullData.A.row (147601 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1068631) := ⟨Elkies28.K28Z036.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147601 : Fin 149155) 1068631
    Elkies28.K28Z036.datum007.translatedRoot Elkies28.K28Z036.datum008.translatedRoot Elkies28.K28Z036.datum009.translatedRoot
    Elkies28.K28Z036.datum007.exponent Elkies28.K28Z036.datum008.exponent Elkies28.K28Z036.datum009.exponent
    Elkies28.K28Z036.datum007.root Elkies28.K28Z036.datum008.root Elkies28.K28Z036.datum009.root
    83424 83425 83426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum007 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum007 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum007 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum008 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum008 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum008 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum009 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum009 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum009 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147601) =
      [(83424, 2), (83425, 2), (83426, 2)])

/-- Fully split scalar CSR row 147602, above 1068701. -/
theorem row_147602 : ordinaryPi (FullData.A.row (147602 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1068701) := ⟨Elkies28.K28Z036.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147602 : Fin 149155) 1068701
    Elkies28.K28Z036.datum010.translatedRoot Elkies28.K28Z036.datum011.translatedRoot Elkies28.K28Z036.datum012.translatedRoot
    Elkies28.K28Z036.datum010.exponent Elkies28.K28Z036.datum011.exponent Elkies28.K28Z036.datum012.exponent
    Elkies28.K28Z036.datum010.root Elkies28.K28Z036.datum011.root Elkies28.K28Z036.datum012.root
    83427 83428 83429
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum010 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum010 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum010 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum011 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum011 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum011 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum012 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum012 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum012 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83429, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147602) =
      [(83427, 2), (83428, 2), (83429, 2)])

/-- Fully split scalar CSR row 147603, above 1068871. -/
theorem row_147603 : ordinaryPi (FullData.A.row (147603 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1068871) := ⟨Elkies28.K28Z036.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147603 : Fin 149155) 1068871
    Elkies28.K28Z036.datum025.translatedRoot Elkies28.K28Z036.datum026.translatedRoot Elkies28.K28Z036.datum027.translatedRoot
    Elkies28.K28Z036.datum025.exponent Elkies28.K28Z036.datum026.exponent Elkies28.K28Z036.datum027.exponent
    Elkies28.K28Z036.datum025.root Elkies28.K28Z036.datum026.root Elkies28.K28Z036.datum027.root
    83442 83443 83444
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum025 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum025 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum025 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum026 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum026 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum026 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum027 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum027 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum027 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83444, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147603) =
      [(83442, 2), (83443, 2), (83444, 2)])

/-- Fully split scalar CSR row 147604, above 1069099. -/
theorem row_147604 : ordinaryPi (FullData.A.row (147604 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1069099) := ⟨Elkies28.K28Z036.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147604 : Fin 149155) 1069099
    Elkies28.K28Z036.datum035.translatedRoot Elkies28.K28Z036.datum036.translatedRoot Elkies28.K28Z036.datum037.translatedRoot
    Elkies28.K28Z036.datum035.exponent Elkies28.K28Z036.datum036.exponent Elkies28.K28Z036.datum037.exponent
    Elkies28.K28Z036.datum035.root Elkies28.K28Z036.datum036.root Elkies28.K28Z036.datum037.root
    83452 83453 83454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum035 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum035 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum035 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum036 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum036 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum036 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum037 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum037 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum037 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147604) =
      [(83452, 2), (83453, 2), (83454, 2)])

/-- Fully split scalar CSR row 147605, above 1069127. -/
theorem row_147605 : ordinaryPi (FullData.A.row (147605 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1069127) := ⟨Elkies28.K28Z036.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147605 : Fin 149155) 1069127
    Elkies28.K28Z036.datum038.translatedRoot Elkies28.K28Z036.datum039.translatedRoot Elkies28.K28Z036.datum040.translatedRoot
    Elkies28.K28Z036.datum038.exponent Elkies28.K28Z036.datum039.exponent Elkies28.K28Z036.datum040.exponent
    Elkies28.K28Z036.datum038.root Elkies28.K28Z036.datum039.root Elkies28.K28Z036.datum040.root
    83455 83456 83457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum038 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum038 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum038 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum039 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum039 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum039 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum040 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum040 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum040 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147605) =
      [(83455, 2), (83456, 2), (83457, 2)])

/-- Fully split scalar CSR row 147606, above 1069171. -/
theorem row_147606 : ordinaryPi (FullData.A.row (147606 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1069171) := ⟨Elkies28.K28Z036.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147606 : Fin 149155) 1069171
    Elkies28.K28Z036.datum042.translatedRoot Elkies28.K28Z036.datum043.translatedRoot Elkies28.K28Z036.datum044.translatedRoot
    Elkies28.K28Z036.datum042.exponent Elkies28.K28Z036.datum043.exponent Elkies28.K28Z036.datum044.exponent
    Elkies28.K28Z036.datum042.root Elkies28.K28Z036.datum043.root Elkies28.K28Z036.datum044.root
    83459 83460 83461
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum042 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum042 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum042 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum043 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum043 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum043 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum044 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum044 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum044 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83461, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147606) =
      [(83459, 2), (83460, 2), (83461, 2)])

/-- Fully split scalar CSR row 147607, above 1069303. -/
theorem row_147607 : ordinaryPi (FullData.A.row (147607 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1069303) := ⟨Elkies28.K28Z036.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147607 : Fin 149155) 1069303
    Elkies28.K28Z036.datum052.translatedRoot Elkies28.K28Z036.datum053.translatedRoot Elkies28.K28Z036.datum054.translatedRoot
    Elkies28.K28Z036.datum052.exponent Elkies28.K28Z036.datum053.exponent Elkies28.K28Z036.datum054.exponent
    Elkies28.K28Z036.datum052.root Elkies28.K28Z036.datum053.root Elkies28.K28Z036.datum054.root
    83469 83470 83471
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum052 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum052 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum052 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum053 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum053 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum053 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum054 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum054 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum054 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83471, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147607) =
      [(83469, 2), (83470, 2), (83471, 2)])

/-- Fully split scalar CSR row 147608, above 1069379. -/
theorem row_147608 : ordinaryPi (FullData.A.row (147608 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1069379) := ⟨Elkies28.K28Z036.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147608 : Fin 149155) 1069379
    Elkies28.K28Z036.datum057.translatedRoot Elkies28.K28Z036.datum058.translatedRoot Elkies28.K28Z036.datum059.translatedRoot
    Elkies28.K28Z036.datum057.exponent Elkies28.K28Z036.datum058.exponent Elkies28.K28Z036.datum059.exponent
    Elkies28.K28Z036.datum057.root Elkies28.K28Z036.datum058.root Elkies28.K28Z036.datum059.root
    83474 83475 83476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum057 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum057 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum057 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum058 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum058 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum058 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum059 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum059 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum059 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147608) =
      [(83474, 2), (83475, 2), (83476, 2)])

/-- Fully split scalar CSR row 147609, above 1069561. -/
theorem row_147609 : ordinaryPi (FullData.A.row (147609 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1069561) := ⟨Elkies28.K28Z036.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147609 : Fin 149155) 1069561
    Elkies28.K28Z036.datum072.translatedRoot Elkies28.K28Z036.datum073.translatedRoot Elkies28.K28Z036.datum074.translatedRoot
    Elkies28.K28Z036.datum072.exponent Elkies28.K28Z036.datum073.exponent Elkies28.K28Z036.datum074.exponent
    Elkies28.K28Z036.datum072.root Elkies28.K28Z036.datum073.root Elkies28.K28Z036.datum074.root
    83489 83490 83491
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum072 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum072 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum072 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum073 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum073 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum073 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum074 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum074 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum074 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83491, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147609) =
      [(83489, 2), (83490, 2), (83491, 2)])

/-- Fully split scalar CSR row 147610, above 1069573. -/
theorem row_147610 : ordinaryPi (FullData.A.row (147610 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1069573) := ⟨Elkies28.K28Z036.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147610 : Fin 149155) 1069573
    Elkies28.K28Z036.datum076.translatedRoot Elkies28.K28Z036.datum077.translatedRoot Elkies28.K28Z036.datum078.translatedRoot
    Elkies28.K28Z036.datum076.exponent Elkies28.K28Z036.datum077.exponent Elkies28.K28Z036.datum078.exponent
    Elkies28.K28Z036.datum076.root Elkies28.K28Z036.datum077.root Elkies28.K28Z036.datum078.root
    83493 83494 83495
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum076 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum076 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum076 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum077 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum077 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum077 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum078 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum078 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum078 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83495, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147610) =
      [(83493, 2), (83494, 2), (83495, 2)])

/-- Fully split scalar CSR row 147611, above 1069639. -/
theorem row_147611 : ordinaryPi (FullData.A.row (147611 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1069639) := ⟨Elkies28.K28Z036.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147611 : Fin 149155) 1069639
    Elkies28.K28Z036.datum084.translatedRoot Elkies28.K28Z036.datum085.translatedRoot Elkies28.K28Z036.datum086.translatedRoot
    Elkies28.K28Z036.datum084.exponent Elkies28.K28Z036.datum085.exponent Elkies28.K28Z036.datum086.exponent
    Elkies28.K28Z036.datum084.root Elkies28.K28Z036.datum085.root Elkies28.K28Z036.datum086.root
    83501 83502 83503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum084 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum084 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum084 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum085 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum085 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum085 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum086 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum086 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum086 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147611) =
      [(83501, 2), (83502, 2), (83503, 2)])

/-- Fully split scalar CSR row 147612, above 1069697. -/
theorem row_147612 : ordinaryPi (FullData.A.row (147612 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1069697) := ⟨Elkies28.K28Z036.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147612 : Fin 149155) 1069697
    Elkies28.K28Z036.datum089.translatedRoot Elkies28.K28Z036.datum090.translatedRoot Elkies28.K28Z036.datum091.translatedRoot
    Elkies28.K28Z036.datum089.exponent Elkies28.K28Z036.datum090.exponent Elkies28.K28Z036.datum091.exponent
    Elkies28.K28Z036.datum089.root Elkies28.K28Z036.datum090.root Elkies28.K28Z036.datum091.root
    83506 83507 83508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum089 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum089 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum089 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum090 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum090 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum090 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum091 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum091 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum091 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147612) =
      [(83506, 2), (83507, 2), (83508, 2)])

/-- Fully split scalar CSR row 147613, above 1069811. -/
theorem row_147613 : ordinaryPi (FullData.A.row (147613 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1069811) := ⟨Elkies28.K28Z036.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147613 : Fin 149155) 1069811
    Elkies28.K28Z036.datum094.translatedRoot Elkies28.K28Z036.datum095.translatedRoot Elkies28.K28Z036.datum096.translatedRoot
    Elkies28.K28Z036.datum094.exponent Elkies28.K28Z036.datum095.exponent Elkies28.K28Z036.datum096.exponent
    Elkies28.K28Z036.datum094.root Elkies28.K28Z036.datum095.root Elkies28.K28Z036.datum096.root
    83511 83512 83513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum094 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum094 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum094 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum095 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum095 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum095 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum096 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum096 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum096 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147613) =
      [(83511, 2), (83512, 2), (83513, 2)])

/-- Fully split scalar CSR row 147614, above 1069927. -/
theorem row_147614 : ordinaryPi (FullData.A.row (147614 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1069927) := ⟨Elkies28.K28Z036.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147614 : Fin 149155) 1069927
    Elkies28.K28Z036.datum100.translatedRoot Elkies28.K28Z036.datum101.translatedRoot Elkies28.K28Z036.datum102.translatedRoot
    Elkies28.K28Z036.datum100.exponent Elkies28.K28Z036.datum101.exponent Elkies28.K28Z036.datum102.exponent
    Elkies28.K28Z036.datum100.root Elkies28.K28Z036.datum101.root Elkies28.K28Z036.datum102.root
    83517 83518 83519
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum100 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum100 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum100 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum101 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum101 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum101 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum102 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum102 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum102 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83519, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147614) =
      [(83517, 2), (83518, 2), (83519, 2)])

/-- Fully split scalar CSR row 147615, above 1070081. -/
theorem row_147615 : ordinaryPi (FullData.A.row (147615 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1070081) := ⟨Elkies28.K28Z036.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147615 : Fin 149155) 1070081
    Elkies28.K28Z036.datum112.translatedRoot Elkies28.K28Z036.datum113.translatedRoot Elkies28.K28Z036.datum114.translatedRoot
    Elkies28.K28Z036.datum112.exponent Elkies28.K28Z036.datum113.exponent Elkies28.K28Z036.datum114.exponent
    Elkies28.K28Z036.datum112.root Elkies28.K28Z036.datum113.root Elkies28.K28Z036.datum114.root
    83529 83530 83531
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum112 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum112 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum112 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum113 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum113 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum113 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum114 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum114 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum114 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83531, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147615) =
      [(83529, 2), (83530, 2), (83531, 2)])

/-- Fully split scalar CSR row 147616, above 1070093. -/
theorem row_147616 : ordinaryPi (FullData.A.row (147616 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1070093) := ⟨Elkies28.K28Z036.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147616 : Fin 149155) 1070093
    Elkies28.K28Z036.datum115.translatedRoot Elkies28.K28Z036.datum116.translatedRoot Elkies28.K28Z036.datum117.translatedRoot
    Elkies28.K28Z036.datum115.exponent Elkies28.K28Z036.datum116.exponent Elkies28.K28Z036.datum117.exponent
    Elkies28.K28Z036.datum115.root Elkies28.K28Z036.datum116.root Elkies28.K28Z036.datum117.root
    83532 83533 83534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum115 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum115 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum115 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum116 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum116 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum116 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum117 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum117 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum117 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147616) =
      [(83532, 2), (83533, 2), (83534, 2)])

/-- Fully split scalar CSR row 147617, above 1070131. -/
theorem row_147617 : ordinaryPi (FullData.A.row (147617 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1070131) := ⟨Elkies28.K28Z036.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147617 : Fin 149155) 1070131
    Elkies28.K28Z036.datum118.translatedRoot Elkies28.K28Z036.datum119.translatedRoot Elkies28.K28Z036.datum120.translatedRoot
    Elkies28.K28Z036.datum118.exponent Elkies28.K28Z036.datum119.exponent Elkies28.K28Z036.datum120.exponent
    Elkies28.K28Z036.datum118.root Elkies28.K28Z036.datum119.root Elkies28.K28Z036.datum120.root
    83535 83536 83537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum118 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum118 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum118 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum119 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum119 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum119 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum120 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum120 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum120 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147617) =
      [(83535, 2), (83536, 2), (83537, 2)])

/-- Fully split scalar CSR row 147618, above 1070323. -/
theorem row_147618 : ordinaryPi (FullData.A.row (147618 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1070323) := ⟨Elkies28.K28Z036.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147618 : Fin 149155) 1070323
    Elkies28.K28Z036.datum130.translatedRoot Elkies28.K28Z036.datum131.translatedRoot Elkies28.K28Z036.datum132.translatedRoot
    Elkies28.K28Z036.datum130.exponent Elkies28.K28Z036.datum131.exponent Elkies28.K28Z036.datum132.exponent
    Elkies28.K28Z036.datum130.root Elkies28.K28Z036.datum131.root Elkies28.K28Z036.datum132.root
    83547 83548 83549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum130 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum130 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum130 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum131 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum131 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum131 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum132 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum132 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum132 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147618) =
      [(83547, 2), (83548, 2), (83549, 2)])

/-- Fully split scalar CSR row 147619, above 1070621. -/
theorem row_147619 : ordinaryPi (FullData.A.row (147619 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1070621) := ⟨Elkies28.K28Z036.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147619 : Fin 149155) 1070621
    Elkies28.K28Z036.datum151.translatedRoot Elkies28.K28Z036.datum152.translatedRoot Elkies28.K28Z036.datum153.translatedRoot
    Elkies28.K28Z036.datum151.exponent Elkies28.K28Z036.datum152.exponent Elkies28.K28Z036.datum153.exponent
    Elkies28.K28Z036.datum151.root Elkies28.K28Z036.datum152.root Elkies28.K28Z036.datum153.root
    83568 83569 83570
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum151 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum151 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum151 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum152 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum152 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum152 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum153 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum153 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum153 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83570, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147619) =
      [(83568, 2), (83569, 2), (83570, 2)])

/-- Fully split scalar CSR row 147620, above 1070753. -/
theorem row_147620 : ordinaryPi (FullData.A.row (147620 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1070753) := ⟨Elkies28.K28Z036.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147620 : Fin 149155) 1070753
    Elkies28.K28Z036.datum157.translatedRoot Elkies28.K28Z036.datum158.translatedRoot Elkies28.K28Z036.datum159.translatedRoot
    Elkies28.K28Z036.datum157.exponent Elkies28.K28Z036.datum158.exponent Elkies28.K28Z036.datum159.exponent
    Elkies28.K28Z036.datum157.root Elkies28.K28Z036.datum158.root Elkies28.K28Z036.datum159.root
    83574 83575 83576
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum157 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum157 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum157 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum158 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum158 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum158 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum159 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum159 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum159 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83576, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147620) =
      [(83574, 2), (83575, 2), (83576, 2)])

/-- Fully split scalar CSR row 147621, above 1070843. -/
theorem row_147621 : ordinaryPi (FullData.A.row (147621 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1070843) := ⟨Elkies28.K28Z036.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147621 : Fin 149155) 1070843
    Elkies28.K28Z036.datum164.translatedRoot Elkies28.K28Z036.datum165.translatedRoot Elkies28.K28Z036.datum166.translatedRoot
    Elkies28.K28Z036.datum164.exponent Elkies28.K28Z036.datum165.exponent Elkies28.K28Z036.datum166.exponent
    Elkies28.K28Z036.datum164.root Elkies28.K28Z036.datum165.root Elkies28.K28Z036.datum166.root
    83581 83582 83583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum164 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum164 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum164 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum165 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum165 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum165 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum166 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum166 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum166 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147621) =
      [(83581, 2), (83582, 2), (83583, 2)])

/-- Fully split scalar CSR row 147622, above 1070933. -/
theorem row_147622 : ordinaryPi (FullData.A.row (147622 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1070933) := ⟨Elkies28.K28Z036.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147622 : Fin 149155) 1070933
    Elkies28.K28Z036.datum170.translatedRoot Elkies28.K28Z036.datum171.translatedRoot Elkies28.K28Z036.datum172.translatedRoot
    Elkies28.K28Z036.datum170.exponent Elkies28.K28Z036.datum171.exponent Elkies28.K28Z036.datum172.exponent
    Elkies28.K28Z036.datum170.root Elkies28.K28Z036.datum171.root Elkies28.K28Z036.datum172.root
    83587 83588 83589
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum170 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum170 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum170 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum171 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum171 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum171 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum172 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum172 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum172 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83589, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147622) =
      [(83587, 2), (83588, 2), (83589, 2)])

/-- Fully split scalar CSR row 147623, above 1070947. -/
theorem row_147623 : ordinaryPi (FullData.A.row (147623 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1070947) := ⟨Elkies28.K28Z036.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147623 : Fin 149155) 1070947
    Elkies28.K28Z036.datum173.translatedRoot Elkies28.K28Z036.datum174.translatedRoot Elkies28.K28Z036.datum175.translatedRoot
    Elkies28.K28Z036.datum173.exponent Elkies28.K28Z036.datum174.exponent Elkies28.K28Z036.datum175.exponent
    Elkies28.K28Z036.datum173.root Elkies28.K28Z036.datum174.root Elkies28.K28Z036.datum175.root
    83590 83591 83592
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum173 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum173 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum173 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum174 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum174 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum174 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum175 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum175 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum175 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83592, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147623) =
      [(83590, 2), (83591, 2), (83592, 2)])

/-- Fully split scalar CSR row 147624, above 1071067. -/
theorem row_147624 : ordinaryPi (FullData.A.row (147624 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1071067) := ⟨Elkies28.K28Z036.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147624 : Fin 149155) 1071067
    Elkies28.K28Z036.datum179.translatedRoot Elkies28.K28Z036.datum180.translatedRoot Elkies28.K28Z036.datum181.translatedRoot
    Elkies28.K28Z036.datum179.exponent Elkies28.K28Z036.datum180.exponent Elkies28.K28Z036.datum181.exponent
    Elkies28.K28Z036.datum179.root Elkies28.K28Z036.datum180.root Elkies28.K28Z036.datum181.root
    83596 83597 83598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum179 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum179 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum179 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum180 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum180 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum180 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum181 ∈ Elkies28.K28C417.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum181 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum181 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147624) =
      [(83596, 2), (83597, 2), (83598, 2)])

/-- Fully split scalar CSR row 147625, above 1071139. -/
theorem row_147625 : ordinaryPi (FullData.A.row (147625 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1071139) := ⟨Elkies28.K28Z036.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147625 : Fin 149155) 1071139
    Elkies28.K28Z036.datum183.translatedRoot Elkies28.K28Z036.datum184.translatedRoot Elkies28.K28Z036.datum185.translatedRoot
    Elkies28.K28Z036.datum183.exponent Elkies28.K28Z036.datum184.exponent Elkies28.K28Z036.datum185.exponent
    Elkies28.K28Z036.datum183.root Elkies28.K28Z036.datum184.root Elkies28.K28Z036.datum185.root
    83600 83601 83602
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum183 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum183 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum183 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum184 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum184 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum184 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum185 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum185 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum185 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83602, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147625) =
      [(83600, 2), (83601, 2), (83602, 2)])

/-- Fully split scalar CSR row 147626, above 1071181. -/
theorem row_147626 : ordinaryPi (FullData.A.row (147626 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1071181) := ⟨Elkies28.K28Z036.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147626 : Fin 149155) 1071181
    Elkies28.K28Z036.datum189.translatedRoot Elkies28.K28Z036.datum190.translatedRoot Elkies28.K28Z036.datum191.translatedRoot
    Elkies28.K28Z036.datum189.exponent Elkies28.K28Z036.datum190.exponent Elkies28.K28Z036.datum191.exponent
    Elkies28.K28Z036.datum189.root Elkies28.K28Z036.datum190.root Elkies28.K28Z036.datum191.root
    83606 83607 83608
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum189 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum189 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum189 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum190 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum190 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum190 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum191 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum191 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum191 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83608, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147626) =
      [(83606, 2), (83607, 2), (83608, 2)])

/-- Fully split scalar CSR row 147627, above 1071601. -/
theorem row_147627 : ordinaryPi (FullData.A.row (147627 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1071601) := ⟨Elkies28.K28Z036.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147627 : Fin 149155) 1071601
    Elkies28.K28Z036.datum214.translatedRoot Elkies28.K28Z036.datum215.translatedRoot Elkies28.K28Z036.datum216.translatedRoot
    Elkies28.K28Z036.datum214.exponent Elkies28.K28Z036.datum215.exponent Elkies28.K28Z036.datum216.exponent
    Elkies28.K28Z036.datum214.root Elkies28.K28Z036.datum215.root Elkies28.K28Z036.datum216.root
    83631 83632 83633
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum214 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum214 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum214 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum215 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum215 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum215 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum216 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum216 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum216 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83633, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147627) =
      [(83631, 2), (83632, 2), (83633, 2)])

/-- Fully split scalar CSR row 147628, above 1071659. -/
theorem row_147628 : ordinaryPi (FullData.A.row (147628 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1071659) := ⟨Elkies28.K28Z036.datum218.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147628 : Fin 149155) 1071659
    Elkies28.K28Z036.datum218.translatedRoot Elkies28.K28Z036.datum219.translatedRoot Elkies28.K28Z036.datum220.translatedRoot
    Elkies28.K28Z036.datum218.exponent Elkies28.K28Z036.datum219.exponent Elkies28.K28Z036.datum220.exponent
    Elkies28.K28Z036.datum218.root Elkies28.K28Z036.datum219.root Elkies28.K28Z036.datum220.root
    83635 83636 83637
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum218 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum218 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum218 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum219 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum219 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum219 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum220 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum220 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum220 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83637, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147628) =
      [(83635, 2), (83636, 2), (83637, 2)])

/-- Fully split scalar CSR row 147629, above 1071761. -/
theorem row_147629 : ordinaryPi (FullData.A.row (147629 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1071761) := ⟨Elkies28.K28Z036.datum225.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147629 : Fin 149155) 1071761
    Elkies28.K28Z036.datum225.translatedRoot Elkies28.K28Z036.datum226.translatedRoot Elkies28.K28Z036.datum227.translatedRoot
    Elkies28.K28Z036.datum225.exponent Elkies28.K28Z036.datum226.exponent Elkies28.K28Z036.datum227.exponent
    Elkies28.K28Z036.datum225.root Elkies28.K28Z036.datum226.root Elkies28.K28Z036.datum227.root
    83642 83643 83644
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum225 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum225 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum225 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum226 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum226 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum226 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum227 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum227 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum227 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83644, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147629) =
      [(83642, 2), (83643, 2), (83644, 2)])

/-- Fully split scalar CSR row 147630, above 1071943. -/
theorem row_147630 : ordinaryPi (FullData.A.row (147630 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1071943) := ⟨Elkies28.K28Z036.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147630 : Fin 149155) 1071943
    Elkies28.K28Z036.datum236.translatedRoot Elkies28.K28Z036.datum237.translatedRoot Elkies28.K28Z036.datum238.translatedRoot
    Elkies28.K28Z036.datum236.exponent Elkies28.K28Z036.datum237.exponent Elkies28.K28Z036.datum238.exponent
    Elkies28.K28Z036.datum236.root Elkies28.K28Z036.datum237.root Elkies28.K28Z036.datum238.root
    83653 83654 83655
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum236 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum236 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum236 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum237 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum237 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum237 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum238 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum238 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum238 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83655, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147630) =
      [(83653, 2), (83654, 2), (83655, 2)])

/-- Fully split scalar CSR row 147631, above 1072009. -/
theorem row_147631 : ordinaryPi (FullData.A.row (147631 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1072009) := ⟨Elkies28.K28Z036.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147631 : Fin 149155) 1072009
    Elkies28.K28Z036.datum242.translatedRoot Elkies28.K28Z036.datum243.translatedRoot Elkies28.K28Z036.datum244.translatedRoot
    Elkies28.K28Z036.datum242.exponent Elkies28.K28Z036.datum243.exponent Elkies28.K28Z036.datum244.exponent
    Elkies28.K28Z036.datum242.root Elkies28.K28Z036.datum243.root Elkies28.K28Z036.datum244.root
    83659 83660 83661
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum242 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum242 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum242 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum243 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum243 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum243 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum244 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum244 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum244 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83661, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147631) =
      [(83659, 2), (83660, 2), (83661, 2)])

/-- Fully split scalar CSR row 147632, above 1072039. -/
theorem row_147632 : ordinaryPi (FullData.A.row (147632 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1072039) := ⟨Elkies28.K28Z036.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147632 : Fin 149155) 1072039
    Elkies28.K28Z036.datum245.translatedRoot Elkies28.K28Z036.datum246.translatedRoot Elkies28.K28Z036.datum247.translatedRoot
    Elkies28.K28Z036.datum245.exponent Elkies28.K28Z036.datum246.exponent Elkies28.K28Z036.datum247.exponent
    Elkies28.K28Z036.datum245.root Elkies28.K28Z036.datum246.root Elkies28.K28Z036.datum247.root
    83662 83663 83664
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum245 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum245 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum245 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum246 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum246 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum246 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum247 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum247 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum247 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83664, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147632) =
      [(83662, 2), (83663, 2), (83664, 2)])

/-- Fully split scalar CSR row 147633, above 1072163. -/
theorem row_147633 : ordinaryPi (FullData.A.row (147633 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1072163) := ⟨Elkies28.K28Z036.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147633 : Fin 149155) 1072163
    Elkies28.K28Z036.datum250.translatedRoot Elkies28.K28Z036.datum251.translatedRoot Elkies28.K28Z036.datum252.translatedRoot
    Elkies28.K28Z036.datum250.exponent Elkies28.K28Z036.datum251.exponent Elkies28.K28Z036.datum252.exponent
    Elkies28.K28Z036.datum250.root Elkies28.K28Z036.datum251.root Elkies28.K28Z036.datum252.root
    83667 83668 83669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum250 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum250 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum250 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum251 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum251 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum251 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum252 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum252 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum252 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147633) =
      [(83667, 2), (83668, 2), (83669, 2)])

/-- Fully split scalar CSR row 147634, above 1072187. -/
theorem row_147634 : ordinaryPi (FullData.A.row (147634 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1072187) := ⟨Elkies28.K28Z036.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147634 : Fin 149155) 1072187
    Elkies28.K28Z036.datum253.translatedRoot Elkies28.K28Z036.datum254.translatedRoot Elkies28.K28Z036.datum255.translatedRoot
    Elkies28.K28Z036.datum253.exponent Elkies28.K28Z036.datum254.exponent Elkies28.K28Z036.datum255.exponent
    Elkies28.K28Z036.datum253.root Elkies28.K28Z036.datum254.root Elkies28.K28Z036.datum255.root
    83670 83671 83672
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum253 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum253 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum253 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum254 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum254 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum254 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum255 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum255 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum255 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83672, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147634) =
      [(83670, 2), (83671, 2), (83672, 2)])

/-- Fully split scalar CSR row 147635, above 1072213. -/
theorem row_147635 : ordinaryPi (FullData.A.row (147635 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1072213) := ⟨Elkies28.K28Z036.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147635 : Fin 149155) 1072213
    Elkies28.K28Z036.datum257.translatedRoot Elkies28.K28Z036.datum258.translatedRoot Elkies28.K28Z036.datum259.translatedRoot
    Elkies28.K28Z036.datum257.exponent Elkies28.K28Z036.datum258.exponent Elkies28.K28Z036.datum259.exponent
    Elkies28.K28Z036.datum257.root Elkies28.K28Z036.datum258.root Elkies28.K28Z036.datum259.root
    83674 83675 83676
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum257 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum257 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum257 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum258 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum258 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum258 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum259 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum259 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum259 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83676, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147635) =
      [(83674, 2), (83675, 2), (83676, 2)])

/-- Fully split scalar CSR row 147636, above 1072339. -/
theorem row_147636 : ordinaryPi (FullData.A.row (147636 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1072339) := ⟨Elkies28.K28Z036.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147636 : Fin 149155) 1072339
    Elkies28.K28Z036.datum262.translatedRoot Elkies28.K28Z036.datum263.translatedRoot Elkies28.K28Z036.datum264.translatedRoot
    Elkies28.K28Z036.datum262.exponent Elkies28.K28Z036.datum263.exponent Elkies28.K28Z036.datum264.exponent
    Elkies28.K28Z036.datum262.root Elkies28.K28Z036.datum263.root Elkies28.K28Z036.datum264.root
    83679 83680 83681
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum262 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum262 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum262 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum263 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum263 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum263 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum264 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum264 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum264 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83681, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147636) =
      [(83679, 2), (83680, 2), (83681, 2)])

/-- Fully split scalar CSR row 147637, above 1072373. -/
theorem row_147637 : ordinaryPi (FullData.A.row (147637 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1072373) := ⟨Elkies28.K28Z036.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147637 : Fin 149155) 1072373
    Elkies28.K28Z036.datum267.translatedRoot Elkies28.K28Z036.datum268.translatedRoot Elkies28.K28Z036.datum269.translatedRoot
    Elkies28.K28Z036.datum267.exponent Elkies28.K28Z036.datum268.exponent Elkies28.K28Z036.datum269.exponent
    Elkies28.K28Z036.datum267.root Elkies28.K28Z036.datum268.root Elkies28.K28Z036.datum269.root
    83684 83685 83686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum267 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum267 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum267 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum268 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum268 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum268 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum269 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum269 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum269 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147637) =
      [(83684, 2), (83685, 2), (83686, 2)])

/-- Fully split scalar CSR row 147638, above 1072429. -/
theorem row_147638 : ordinaryPi (FullData.A.row (147638 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1072429) := ⟨Elkies28.K28Z036.datum270.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147638 : Fin 149155) 1072429
    Elkies28.K28Z036.datum270.translatedRoot Elkies28.K28Z036.datum271.translatedRoot Elkies28.K28Z036.datum272.translatedRoot
    Elkies28.K28Z036.datum270.exponent Elkies28.K28Z036.datum271.exponent Elkies28.K28Z036.datum272.exponent
    Elkies28.K28Z036.datum270.root Elkies28.K28Z036.datum271.root Elkies28.K28Z036.datum272.root
    83687 83688 83689
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum270 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum270 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum270 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum271 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum271 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum271 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum272 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum272 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum272 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83689, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147638) =
      [(83687, 2), (83688, 2), (83689, 2)])

/-- Fully split scalar CSR row 147639, above 1072471. -/
theorem row_147639 : ordinaryPi (FullData.A.row (147639 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1072471) := ⟨Elkies28.K28Z036.datum275.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147639 : Fin 149155) 1072471
    Elkies28.K28Z036.datum275.translatedRoot Elkies28.K28Z036.datum276.translatedRoot Elkies28.K28Z036.datum277.translatedRoot
    Elkies28.K28Z036.datum275.exponent Elkies28.K28Z036.datum276.exponent Elkies28.K28Z036.datum277.exponent
    Elkies28.K28Z036.datum275.root Elkies28.K28Z036.datum276.root Elkies28.K28Z036.datum277.root
    83692 83693 83694
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum275 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum275 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum275 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum276 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum276 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum276 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum277 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum277 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum277 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83694, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147639) =
      [(83692, 2), (83693, 2), (83694, 2)])

/-- Fully split scalar CSR row 147640, above 1072517. -/
theorem row_147640 : ordinaryPi (FullData.A.row (147640 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1072517) := ⟨Elkies28.K28Z036.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147640 : Fin 149155) 1072517
    Elkies28.K28Z036.datum278.translatedRoot Elkies28.K28Z036.datum279.translatedRoot Elkies28.K28Z036.datum280.translatedRoot
    Elkies28.K28Z036.datum278.exponent Elkies28.K28Z036.datum279.exponent Elkies28.K28Z036.datum280.exponent
    Elkies28.K28Z036.datum278.root Elkies28.K28Z036.datum279.root Elkies28.K28Z036.datum280.root
    83695 83696 83697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum278 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum278 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum278 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum279 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum279 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum279 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum280 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum280 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum280 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147640) =
      [(83695, 2), (83696, 2), (83697, 2)])

/-- Fully split scalar CSR row 147641, above 1072957. -/
theorem row_147641 : ordinaryPi (FullData.A.row (147641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1072957) := ⟨Elkies28.K28Z036.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147641 : Fin 149155) 1072957
    Elkies28.K28Z036.datum298.translatedRoot Elkies28.K28Z036.datum299.translatedRoot Elkies28.K28Z036.datum300.translatedRoot
    Elkies28.K28Z036.datum298.exponent Elkies28.K28Z036.datum299.exponent Elkies28.K28Z036.datum300.exponent
    Elkies28.K28Z036.datum298.root Elkies28.K28Z036.datum299.root Elkies28.K28Z036.datum300.root
    83715 83716 83717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum298 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum298 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum298 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum299 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum299 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum299 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum300 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum300 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum300 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147641) =
      [(83715, 2), (83716, 2), (83717, 2)])

/-- Fully split scalar CSR row 147642, above 1072969. -/
theorem row_147642 : ordinaryPi (FullData.A.row (147642 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1072969) := ⟨Elkies28.K28Z036.datum302.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147642 : Fin 149155) 1072969
    Elkies28.K28Z036.datum302.translatedRoot Elkies28.K28Z036.datum303.translatedRoot Elkies28.K28Z036.datum304.translatedRoot
    Elkies28.K28Z036.datum302.exponent Elkies28.K28Z036.datum303.exponent Elkies28.K28Z036.datum304.exponent
    Elkies28.K28Z036.datum302.root Elkies28.K28Z036.datum303.root Elkies28.K28Z036.datum304.root
    83719 83720 83721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum302 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum302 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum302 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum303 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum303 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum303 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum304 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum304 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum304 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147642) =
      [(83719, 2), (83720, 2), (83721, 2)])

/-- Fully split scalar CSR row 147643, above 1073089. -/
theorem row_147643 : ordinaryPi (FullData.A.row (147643 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073089) := ⟨Elkies28.K28Z036.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147643 : Fin 149155) 1073089
    Elkies28.K28Z036.datum308.translatedRoot Elkies28.K28Z036.datum309.translatedRoot Elkies28.K28Z036.datum310.translatedRoot
    Elkies28.K28Z036.datum308.exponent Elkies28.K28Z036.datum309.exponent Elkies28.K28Z036.datum310.exponent
    Elkies28.K28Z036.datum308.root Elkies28.K28Z036.datum309.root Elkies28.K28Z036.datum310.root
    83725 83726 83727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum308 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum308 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum308 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum309 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum309 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum309 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum310 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum310 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum310 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147643) =
      [(83725, 2), (83726, 2), (83727, 2)])

/-- Fully split scalar CSR row 147644, above 1073143. -/
theorem row_147644 : ordinaryPi (FullData.A.row (147644 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073143) := ⟨Elkies28.K28Z036.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147644 : Fin 149155) 1073143
    Elkies28.K28Z036.datum312.translatedRoot Elkies28.K28Z036.datum313.translatedRoot Elkies28.K28Z036.datum314.translatedRoot
    Elkies28.K28Z036.datum312.exponent Elkies28.K28Z036.datum313.exponent Elkies28.K28Z036.datum314.exponent
    Elkies28.K28Z036.datum312.root Elkies28.K28Z036.datum313.root Elkies28.K28Z036.datum314.root
    83729 83730 83731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum312 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum312 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum312 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum313 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum313 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum313 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum314 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum314 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum314 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147644) =
      [(83729, 2), (83730, 2), (83731, 2)])

/-- Fully split scalar CSR row 147645, above 1073209. -/
theorem row_147645 : ordinaryPi (FullData.A.row (147645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073209) := ⟨Elkies28.K28Z036.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147645 : Fin 149155) 1073209
    Elkies28.K28Z036.datum317.translatedRoot Elkies28.K28Z036.datum318.translatedRoot Elkies28.K28Z036.datum319.translatedRoot
    Elkies28.K28Z036.datum317.exponent Elkies28.K28Z036.datum318.exponent Elkies28.K28Z036.datum319.exponent
    Elkies28.K28Z036.datum317.root Elkies28.K28Z036.datum318.root Elkies28.K28Z036.datum319.root
    83734 83735 83736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum317 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum317 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum317 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum318 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum318 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum318 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum319 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum319 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum319 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147645) =
      [(83734, 2), (83735, 2), (83736, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
