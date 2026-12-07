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
/-- Fully split scalar CSR row 145346, above 886339. -/
theorem row_145346 : ordinaryPi (FullData.A.row (145346 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 886339) := ⟨Elkies28.K28Z022.datum737.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145346 : Fin 149155) 886339
    Elkies28.K28Z022.datum737.translatedRoot Elkies28.K28Z022.datum738.translatedRoot Elkies28.K28Z022.datum739.translatedRoot
    Elkies28.K28Z022.datum737.exponent Elkies28.K28Z022.datum738.exponent Elkies28.K28Z022.datum739.exponent
    Elkies28.K28Z022.datum737.root Elkies28.K28Z022.datum738.root Elkies28.K28Z022.datum739.root
    70154 70155 70156
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum737 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum737 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum737 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum738 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum738 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum738 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum739 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum739 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum739 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum739 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum739 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70156, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145346) =
      [(70154, 2), (70155, 2), (70156, 2)])

/-- Fully split scalar CSR row 145347, above 886463. -/
theorem row_145347 : ordinaryPi (FullData.A.row (145347 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 886463) := ⟨Elkies28.K28Z022.datum745.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145347 : Fin 149155) 886463
    Elkies28.K28Z022.datum745.translatedRoot Elkies28.K28Z022.datum746.translatedRoot Elkies28.K28Z022.datum747.translatedRoot
    Elkies28.K28Z022.datum745.exponent Elkies28.K28Z022.datum746.exponent Elkies28.K28Z022.datum747.exponent
    Elkies28.K28Z022.datum745.root Elkies28.K28Z022.datum746.root Elkies28.K28Z022.datum747.root
    70162 70163 70164
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum745 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum745 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum745 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum746 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum746 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum746 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum747 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum747 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum747 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70164, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145347) =
      [(70162, 2), (70163, 2), (70164, 2)])

/-- Fully split scalar CSR row 145348, above 886511. -/
theorem row_145348 : ordinaryPi (FullData.A.row (145348 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 886511) := ⟨Elkies28.K28Z022.datum751.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145348 : Fin 149155) 886511
    Elkies28.K28Z022.datum751.translatedRoot Elkies28.K28Z022.datum752.translatedRoot Elkies28.K28Z022.datum753.translatedRoot
    Elkies28.K28Z022.datum751.exponent Elkies28.K28Z022.datum752.exponent Elkies28.K28Z022.datum753.exponent
    Elkies28.K28Z022.datum751.root Elkies28.K28Z022.datum752.root Elkies28.K28Z022.datum753.root
    70168 70169 70170
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum751 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum751 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum751 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum752 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum752 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum752 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum753 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum753 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum753 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70170, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145348) =
      [(70168, 2), (70169, 2), (70170, 2)])

/-- Fully split scalar CSR row 145349, above 886541. -/
theorem row_145349 : ordinaryPi (FullData.A.row (145349 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 886541) := ⟨Elkies28.K28Z022.datum756.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145349 : Fin 149155) 886541
    Elkies28.K28Z022.datum756.translatedRoot Elkies28.K28Z022.datum757.translatedRoot Elkies28.K28Z022.datum758.translatedRoot
    Elkies28.K28Z022.datum756.exponent Elkies28.K28Z022.datum757.exponent Elkies28.K28Z022.datum758.exponent
    Elkies28.K28Z022.datum756.root Elkies28.K28Z022.datum757.root Elkies28.K28Z022.datum758.root
    70173 70174 70175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum756 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum756 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum756 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum757 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum757 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum757 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum758 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum758 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum758 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145349) =
      [(70173, 2), (70174, 2), (70175, 2)])

/-- Fully split scalar CSR row 145350, above 886583. -/
theorem row_145350 : ordinaryPi (FullData.A.row (145350 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 886583) := ⟨Elkies28.K28Z022.datum761.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145350 : Fin 149155) 886583
    Elkies28.K28Z022.datum761.translatedRoot Elkies28.K28Z022.datum762.translatedRoot Elkies28.K28Z022.datum763.translatedRoot
    Elkies28.K28Z022.datum761.exponent Elkies28.K28Z022.datum762.exponent Elkies28.K28Z022.datum763.exponent
    Elkies28.K28Z022.datum761.root Elkies28.K28Z022.datum762.root Elkies28.K28Z022.datum763.root
    70178 70179 70180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum761 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum761 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum761 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum762 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum762 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum762 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum763 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum763 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum763 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145350) =
      [(70178, 2), (70179, 2), (70180, 2)])

/-- Fully split scalar CSR row 145351, above 886913. -/
theorem row_145351 : ordinaryPi (FullData.A.row (145351 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 886913) := ⟨Elkies28.K28Z022.datum773.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145351 : Fin 149155) 886913
    Elkies28.K28Z022.datum773.translatedRoot Elkies28.K28Z022.datum774.translatedRoot Elkies28.K28Z022.datum775.translatedRoot
    Elkies28.K28Z022.datum773.exponent Elkies28.K28Z022.datum774.exponent Elkies28.K28Z022.datum775.exponent
    Elkies28.K28Z022.datum773.root Elkies28.K28Z022.datum774.root Elkies28.K28Z022.datum775.root
    70190 70191 70192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum773 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum773 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum773 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum774 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum774 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum774 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum775 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum775 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum775 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145351) =
      [(70190, 2), (70191, 2), (70192, 2)])

/-- Fully split scalar CSR row 145352, above 886981. -/
theorem row_145352 : ordinaryPi (FullData.A.row (145352 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 886981) := ⟨Elkies28.K28Z022.datum778.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145352 : Fin 149155) 886981
    Elkies28.K28Z022.datum778.translatedRoot Elkies28.K28Z022.datum779.translatedRoot Elkies28.K28Z022.datum780.translatedRoot
    Elkies28.K28Z022.datum778.exponent Elkies28.K28Z022.datum779.exponent Elkies28.K28Z022.datum780.exponent
    Elkies28.K28Z022.datum778.root Elkies28.K28Z022.datum779.root Elkies28.K28Z022.datum780.root
    70195 70196 70197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum778 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum778 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum778 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum779 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum779 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum779 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum780 ∈ Elkies28.K28C350.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum780 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum780 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145352) =
      [(70195, 2), (70196, 2), (70197, 2)])

/-- Fully split scalar CSR row 145353, above 887323. -/
theorem row_145353 : ordinaryPi (FullData.A.row (145353 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 887323) := ⟨Elkies28.K28Z022.datum800.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145353 : Fin 149155) 887323
    Elkies28.K28Z022.datum800.translatedRoot Elkies28.K28Z022.datum801.translatedRoot Elkies28.K28Z022.datum802.translatedRoot
    Elkies28.K28Z022.datum800.exponent Elkies28.K28Z022.datum801.exponent Elkies28.K28Z022.datum802.exponent
    Elkies28.K28Z022.datum800.root Elkies28.K28Z022.datum801.root Elkies28.K28Z022.datum802.root
    70217 70218 70219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum800 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum800 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum800 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum801 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum801 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum801 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum802 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum802 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum802 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145353) =
      [(70217, 2), (70218, 2), (70219, 2)])

/-- Fully split scalar CSR row 145354, above 887377. -/
theorem row_145354 : ordinaryPi (FullData.A.row (145354 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 887377) := ⟨Elkies28.K28Z022.datum803.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145354 : Fin 149155) 887377
    Elkies28.K28Z022.datum803.translatedRoot Elkies28.K28Z022.datum804.translatedRoot Elkies28.K28Z022.datum805.translatedRoot
    Elkies28.K28Z022.datum803.exponent Elkies28.K28Z022.datum804.exponent Elkies28.K28Z022.datum805.exponent
    Elkies28.K28Z022.datum803.root Elkies28.K28Z022.datum804.root Elkies28.K28Z022.datum805.root
    70220 70221 70222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum803 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum803 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum803 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum804 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum804 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum804 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum805 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum805 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum805 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145354) =
      [(70220, 2), (70221, 2), (70222, 2)])

/-- Fully split scalar CSR row 145355, above 887423. -/
theorem row_145355 : ordinaryPi (FullData.A.row (145355 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 887423) := ⟨Elkies28.K28Z022.datum808.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145355 : Fin 149155) 887423
    Elkies28.K28Z022.datum808.translatedRoot Elkies28.K28Z022.datum809.translatedRoot Elkies28.K28Z022.datum810.translatedRoot
    Elkies28.K28Z022.datum808.exponent Elkies28.K28Z022.datum809.exponent Elkies28.K28Z022.datum810.exponent
    Elkies28.K28Z022.datum808.root Elkies28.K28Z022.datum809.root Elkies28.K28Z022.datum810.root
    70225 70226 70227
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum808 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum808 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum808 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum809 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum809 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum809 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum810 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum810 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum810 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70227, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145355) =
      [(70225, 2), (70226, 2), (70227, 2)])

/-- Fully split scalar CSR row 145356, above 887449. -/
theorem row_145356 : ordinaryPi (FullData.A.row (145356 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 887449) := ⟨Elkies28.K28Z022.datum811.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145356 : Fin 149155) 887449
    Elkies28.K28Z022.datum811.translatedRoot Elkies28.K28Z022.datum812.translatedRoot Elkies28.K28Z022.datum813.translatedRoot
    Elkies28.K28Z022.datum811.exponent Elkies28.K28Z022.datum812.exponent Elkies28.K28Z022.datum813.exponent
    Elkies28.K28Z022.datum811.root Elkies28.K28Z022.datum812.root Elkies28.K28Z022.datum813.root
    70228 70229 70230
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum811 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum811 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum811 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum812 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum812 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum812 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum813 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum813 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum813 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70230, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145356) =
      [(70228, 2), (70229, 2), (70230, 2)])

/-- Fully split scalar CSR row 145357, above 887479. -/
theorem row_145357 : ordinaryPi (FullData.A.row (145357 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 887479) := ⟨Elkies28.K28Z022.datum815.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145357 : Fin 149155) 887479
    Elkies28.K28Z022.datum815.translatedRoot Elkies28.K28Z022.datum816.translatedRoot Elkies28.K28Z022.datum817.translatedRoot
    Elkies28.K28Z022.datum815.exponent Elkies28.K28Z022.datum816.exponent Elkies28.K28Z022.datum817.exponent
    Elkies28.K28Z022.datum815.root Elkies28.K28Z022.datum816.root Elkies28.K28Z022.datum817.root
    70232 70233 70234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum815 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum815 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum815 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum816 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum816 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum816 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum817 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum817 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum817 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145357) =
      [(70232, 2), (70233, 2), (70234, 2)])

/-- Fully split scalar CSR row 145358, above 887483. -/
theorem row_145358 : ordinaryPi (FullData.A.row (145358 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 887483) := ⟨Elkies28.K28Z022.datum818.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145358 : Fin 149155) 887483
    Elkies28.K28Z022.datum818.translatedRoot Elkies28.K28Z022.datum819.translatedRoot Elkies28.K28Z022.datum820.translatedRoot
    Elkies28.K28Z022.datum818.exponent Elkies28.K28Z022.datum819.exponent Elkies28.K28Z022.datum820.exponent
    Elkies28.K28Z022.datum818.root Elkies28.K28Z022.datum819.root Elkies28.K28Z022.datum820.root
    70235 70236 70237
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum818 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum818 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum818 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum818 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum818 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum819 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum819 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum819 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum820 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum820 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum820 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70237, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145358) =
      [(70235, 2), (70236, 2), (70237, 2)])

/-- Fully split scalar CSR row 145359, above 887633. -/
theorem row_145359 : ordinaryPi (FullData.A.row (145359 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 887633) := ⟨Elkies28.K28Z022.datum829.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145359 : Fin 149155) 887633
    Elkies28.K28Z022.datum829.translatedRoot Elkies28.K28Z022.datum830.translatedRoot Elkies28.K28Z022.datum831.translatedRoot
    Elkies28.K28Z022.datum829.exponent Elkies28.K28Z022.datum830.exponent Elkies28.K28Z022.datum831.exponent
    Elkies28.K28Z022.datum829.root Elkies28.K28Z022.datum830.root Elkies28.K28Z022.datum831.root
    70246 70247 70248
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum829 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum829 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum829 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum830 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum830 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum830 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum831 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum831 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum831 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70248, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145359) =
      [(70246, 2), (70247, 2), (70248, 2)])

/-- Fully split scalar CSR row 145360, above 887671. -/
theorem row_145360 : ordinaryPi (FullData.A.row (145360 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 887671) := ⟨Elkies28.K28Z022.datum835.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145360 : Fin 149155) 887671
    Elkies28.K28Z022.datum835.translatedRoot Elkies28.K28Z022.datum836.translatedRoot Elkies28.K28Z022.datum837.translatedRoot
    Elkies28.K28Z022.datum835.exponent Elkies28.K28Z022.datum836.exponent Elkies28.K28Z022.datum837.exponent
    Elkies28.K28Z022.datum835.root Elkies28.K28Z022.datum836.root Elkies28.K28Z022.datum837.root
    70252 70253 70254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum835 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum835 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum835 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum836 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum836 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum836 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum837 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum837 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum837 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145360) =
      [(70252, 2), (70253, 2), (70254, 2)])

/-- Fully split scalar CSR row 145361, above 887849. -/
theorem row_145361 : ordinaryPi (FullData.A.row (145361 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 887849) := ⟨Elkies28.K28Z022.datum845.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145361 : Fin 149155) 887849
    Elkies28.K28Z022.datum845.translatedRoot Elkies28.K28Z022.datum846.translatedRoot Elkies28.K28Z022.datum847.translatedRoot
    Elkies28.K28Z022.datum845.exponent Elkies28.K28Z022.datum846.exponent Elkies28.K28Z022.datum847.exponent
    Elkies28.K28Z022.datum845.root Elkies28.K28Z022.datum846.root Elkies28.K28Z022.datum847.root
    70262 70263 70264
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum845 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum845 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum845 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum846 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum846 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum846 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum847 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum847 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum847 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70264, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145361) =
      [(70262, 2), (70263, 2), (70264, 2)])

/-- Fully split scalar CSR row 145362, above 887903. -/
theorem row_145362 : ordinaryPi (FullData.A.row (145362 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 887903) := ⟨Elkies28.K28Z022.datum848.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145362 : Fin 149155) 887903
    Elkies28.K28Z022.datum848.translatedRoot Elkies28.K28Z022.datum849.translatedRoot Elkies28.K28Z022.datum850.translatedRoot
    Elkies28.K28Z022.datum848.exponent Elkies28.K28Z022.datum849.exponent Elkies28.K28Z022.datum850.exponent
    Elkies28.K28Z022.datum848.root Elkies28.K28Z022.datum849.root Elkies28.K28Z022.datum850.root
    70265 70266 70267
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum848 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum848 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum848 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum849 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum849 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum849 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum850 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum850 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum850 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70267, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145362) =
      [(70265, 2), (70266, 2), (70267, 2)])

/-- Fully split scalar CSR row 145363, above 887947. -/
theorem row_145363 : ordinaryPi (FullData.A.row (145363 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 887947) := ⟨Elkies28.K28Z022.datum853.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145363 : Fin 149155) 887947
    Elkies28.K28Z022.datum853.translatedRoot Elkies28.K28Z022.datum854.translatedRoot Elkies28.K28Z022.datum855.translatedRoot
    Elkies28.K28Z022.datum853.exponent Elkies28.K28Z022.datum854.exponent Elkies28.K28Z022.datum855.exponent
    Elkies28.K28Z022.datum853.root Elkies28.K28Z022.datum854.root Elkies28.K28Z022.datum855.root
    70270 70271 70272
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum853 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum853 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum853 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum854 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum854 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum854 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum855 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum855 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum855 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70272, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145363) =
      [(70270, 2), (70271, 2), (70272, 2)])

/-- Fully split scalar CSR row 145364, above 887987. -/
theorem row_145364 : ordinaryPi (FullData.A.row (145364 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 887987) := ⟨Elkies28.K28Z022.datum856.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145364 : Fin 149155) 887987
    Elkies28.K28Z022.datum856.translatedRoot Elkies28.K28Z022.datum857.translatedRoot Elkies28.K28Z022.datum858.translatedRoot
    Elkies28.K28Z022.datum856.exponent Elkies28.K28Z022.datum857.exponent Elkies28.K28Z022.datum858.exponent
    Elkies28.K28Z022.datum856.root Elkies28.K28Z022.datum857.root Elkies28.K28Z022.datum858.root
    70273 70274 70275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum856 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum856 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum856 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum857 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum857 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum857 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum858 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum858 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum858 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145364) =
      [(70273, 2), (70274, 2), (70275, 2)])

/-- Fully split scalar CSR row 145365, above 888059. -/
theorem row_145365 : ordinaryPi (FullData.A.row (145365 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888059) := ⟨Elkies28.K28Z022.datum862.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145365 : Fin 149155) 888059
    Elkies28.K28Z022.datum862.translatedRoot Elkies28.K28Z022.datum863.translatedRoot Elkies28.K28Z022.datum864.translatedRoot
    Elkies28.K28Z022.datum862.exponent Elkies28.K28Z022.datum863.exponent Elkies28.K28Z022.datum864.exponent
    Elkies28.K28Z022.datum862.root Elkies28.K28Z022.datum863.root Elkies28.K28Z022.datum864.root
    70279 70280 70281
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum862 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum862 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum862 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum863 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum863 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum863 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum864 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum864 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum864 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70281, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145365) =
      [(70279, 2), (70280, 2), (70281, 2)])

/-- Fully split scalar CSR row 145366, above 888077. -/
theorem row_145366 : ordinaryPi (FullData.A.row (145366 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888077) := ⟨Elkies28.K28Z022.datum866.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145366 : Fin 149155) 888077
    Elkies28.K28Z022.datum866.translatedRoot Elkies28.K28Z022.datum867.translatedRoot Elkies28.K28Z022.datum868.translatedRoot
    Elkies28.K28Z022.datum866.exponent Elkies28.K28Z022.datum867.exponent Elkies28.K28Z022.datum868.exponent
    Elkies28.K28Z022.datum866.root Elkies28.K28Z022.datum867.root Elkies28.K28Z022.datum868.root
    70283 70284 70285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum866 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum866 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum866 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum867 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum867 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum867 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum868 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum868 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum868 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145366) =
      [(70283, 2), (70284, 2), (70285, 2)])

/-- Fully split scalar CSR row 145367, above 888179. -/
theorem row_145367 : ordinaryPi (FullData.A.row (145367 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888179) := ⟨Elkies28.K28Z022.datum872.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145367 : Fin 149155) 888179
    Elkies28.K28Z022.datum872.translatedRoot Elkies28.K28Z022.datum873.translatedRoot Elkies28.K28Z022.datum874.translatedRoot
    Elkies28.K28Z022.datum872.exponent Elkies28.K28Z022.datum873.exponent Elkies28.K28Z022.datum874.exponent
    Elkies28.K28Z022.datum872.root Elkies28.K28Z022.datum873.root Elkies28.K28Z022.datum874.root
    70289 70290 70291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum872 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum872 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum872 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum873 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum873 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum873 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum874 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum874 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum874 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145367) =
      [(70289, 2), (70290, 2), (70291, 2)])

/-- Fully split scalar CSR row 145368, above 888287. -/
theorem row_145368 : ordinaryPi (FullData.A.row (145368 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888287) := ⟨Elkies28.K28Z022.datum879.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145368 : Fin 149155) 888287
    Elkies28.K28Z022.datum879.translatedRoot Elkies28.K28Z022.datum880.translatedRoot Elkies28.K28Z022.datum881.translatedRoot
    Elkies28.K28Z022.datum879.exponent Elkies28.K28Z022.datum880.exponent Elkies28.K28Z022.datum881.exponent
    Elkies28.K28Z022.datum879.root Elkies28.K28Z022.datum880.root Elkies28.K28Z022.datum881.root
    70296 70297 70298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum879 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum879 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum879 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum880 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum880 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum880 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum881 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum881 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum881 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145368) =
      [(70296, 2), (70297, 2), (70298, 2)])

/-- Fully split scalar CSR row 145369, above 888319. -/
theorem row_145369 : ordinaryPi (FullData.A.row (145369 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888319) := ⟨Elkies28.K28Z022.datum882.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145369 : Fin 149155) 888319
    Elkies28.K28Z022.datum882.translatedRoot Elkies28.K28Z022.datum883.translatedRoot Elkies28.K28Z022.datum884.translatedRoot
    Elkies28.K28Z022.datum882.exponent Elkies28.K28Z022.datum883.exponent Elkies28.K28Z022.datum884.exponent
    Elkies28.K28Z022.datum882.root Elkies28.K28Z022.datum883.root Elkies28.K28Z022.datum884.root
    70299 70300 70301
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum882 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum882 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum882 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum883 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum883 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum883 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum884 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum884 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum884 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70301, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145369) =
      [(70299, 2), (70300, 2), (70301, 2)])

/-- Fully split scalar CSR row 145370, above 888397. -/
theorem row_145370 : ordinaryPi (FullData.A.row (145370 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888397) := ⟨Elkies28.K28Z022.datum889.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145370 : Fin 149155) 888397
    Elkies28.K28Z022.datum889.translatedRoot Elkies28.K28Z022.datum890.translatedRoot Elkies28.K28Z022.datum891.translatedRoot
    Elkies28.K28Z022.datum889.exponent Elkies28.K28Z022.datum890.exponent Elkies28.K28Z022.datum891.exponent
    Elkies28.K28Z022.datum889.root Elkies28.K28Z022.datum890.root Elkies28.K28Z022.datum891.root
    70306 70307 70308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum889 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum889 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum889 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum890 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum890 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum890 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum891 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum891 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum891 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145370) =
      [(70306, 2), (70307, 2), (70308, 2)])

/-- Fully split scalar CSR row 145371, above 888413. -/
theorem row_145371 : ordinaryPi (FullData.A.row (145371 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888413) := ⟨Elkies28.K28Z022.datum892.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145371 : Fin 149155) 888413
    Elkies28.K28Z022.datum892.translatedRoot Elkies28.K28Z022.datum893.translatedRoot Elkies28.K28Z022.datum894.translatedRoot
    Elkies28.K28Z022.datum892.exponent Elkies28.K28Z022.datum893.exponent Elkies28.K28Z022.datum894.exponent
    Elkies28.K28Z022.datum892.root Elkies28.K28Z022.datum893.root Elkies28.K28Z022.datum894.root
    70309 70310 70311
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum892 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum892 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum892 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum893 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum893 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum893 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum894 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum894 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum894 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70311, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145371) =
      [(70309, 2), (70310, 2), (70311, 2)])

/-- Fully split scalar CSR row 145372, above 888427. -/
theorem row_145372 : ordinaryPi (FullData.A.row (145372 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888427) := ⟨Elkies28.K28Z022.datum895.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145372 : Fin 149155) 888427
    Elkies28.K28Z022.datum895.translatedRoot Elkies28.K28Z022.datum896.translatedRoot Elkies28.K28Z022.datum897.translatedRoot
    Elkies28.K28Z022.datum895.exponent Elkies28.K28Z022.datum896.exponent Elkies28.K28Z022.datum897.exponent
    Elkies28.K28Z022.datum895.root Elkies28.K28Z022.datum896.root Elkies28.K28Z022.datum897.root
    70312 70313 70314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum895 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum895 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum895 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum896 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum896 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum896 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum897 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum897 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum897 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145372) =
      [(70312, 2), (70313, 2), (70314, 2)])

/-- Fully split scalar CSR row 145373, above 888773. -/
theorem row_145373 : ordinaryPi (FullData.A.row (145373 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888773) := ⟨Elkies28.K28Z022.datum910.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145373 : Fin 149155) 888773
    Elkies28.K28Z022.datum910.translatedRoot Elkies28.K28Z022.datum911.translatedRoot Elkies28.K28Z022.datum912.translatedRoot
    Elkies28.K28Z022.datum910.exponent Elkies28.K28Z022.datum911.exponent Elkies28.K28Z022.datum912.exponent
    Elkies28.K28Z022.datum910.root Elkies28.K28Z022.datum911.root Elkies28.K28Z022.datum912.root
    70327 70328 70329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum910 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum910 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum910 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum911 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum911 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum911 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum912 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum912 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum912 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145373) =
      [(70327, 2), (70328, 2), (70329, 2)])

/-- Fully split scalar CSR row 145374, above 888781. -/
theorem row_145374 : ordinaryPi (FullData.A.row (145374 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888781) := ⟨Elkies28.K28Z022.datum914.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145374 : Fin 149155) 888781
    Elkies28.K28Z022.datum914.translatedRoot Elkies28.K28Z022.datum915.translatedRoot Elkies28.K28Z022.datum916.translatedRoot
    Elkies28.K28Z022.datum914.exponent Elkies28.K28Z022.datum915.exponent Elkies28.K28Z022.datum916.exponent
    Elkies28.K28Z022.datum914.root Elkies28.K28Z022.datum915.root Elkies28.K28Z022.datum916.root
    70331 70332 70333
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum914 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum914 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum914 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum915 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum915 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum915 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum916 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum916 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum916 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70333, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145374) =
      [(70331, 2), (70332, 2), (70333, 2)])

/-- Fully split scalar CSR row 145375, above 888793. -/
theorem row_145375 : ordinaryPi (FullData.A.row (145375 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888793) := ⟨Elkies28.K28Z022.datum917.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145375 : Fin 149155) 888793
    Elkies28.K28Z022.datum917.translatedRoot Elkies28.K28Z022.datum918.translatedRoot Elkies28.K28Z022.datum919.translatedRoot
    Elkies28.K28Z022.datum917.exponent Elkies28.K28Z022.datum918.exponent Elkies28.K28Z022.datum919.exponent
    Elkies28.K28Z022.datum917.root Elkies28.K28Z022.datum918.root Elkies28.K28Z022.datum919.root
    70334 70335 70336
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum917 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum917 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum917 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum918 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum918 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum918 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum919 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum919 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum919 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70336, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145375) =
      [(70334, 2), (70335, 2), (70336, 2)])

/-- Fully split scalar CSR row 145376, above 888799. -/
theorem row_145376 : ordinaryPi (FullData.A.row (145376 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888799) := ⟨Elkies28.K28Z022.datum920.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145376 : Fin 149155) 888799
    Elkies28.K28Z022.datum920.translatedRoot Elkies28.K28Z022.datum921.translatedRoot Elkies28.K28Z022.datum922.translatedRoot
    Elkies28.K28Z022.datum920.exponent Elkies28.K28Z022.datum921.exponent Elkies28.K28Z022.datum922.exponent
    Elkies28.K28Z022.datum920.root Elkies28.K28Z022.datum921.root Elkies28.K28Z022.datum922.root
    70337 70338 70339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum920 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum920 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum920 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum921 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum921 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum921 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum922 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum922 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum922 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145376) =
      [(70337, 2), (70338, 2), (70339, 2)])

/-- Fully split scalar CSR row 145377, above 888959. -/
theorem row_145377 : ordinaryPi (FullData.A.row (145377 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888959) := ⟨Elkies28.K28Z022.datum929.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145377 : Fin 149155) 888959
    Elkies28.K28Z022.datum929.translatedRoot Elkies28.K28Z022.datum930.translatedRoot Elkies28.K28Z022.datum931.translatedRoot
    Elkies28.K28Z022.datum929.exponent Elkies28.K28Z022.datum930.exponent Elkies28.K28Z022.datum931.exponent
    Elkies28.K28Z022.datum929.root Elkies28.K28Z022.datum930.root Elkies28.K28Z022.datum931.root
    70346 70347 70348
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum929 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum929 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum929 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum930 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum930 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum930 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum931 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum931 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum931 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70348, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145377) =
      [(70346, 2), (70347, 2), (70348, 2)])

/-- Fully split scalar CSR row 145378, above 888961. -/
theorem row_145378 : ordinaryPi (FullData.A.row (145378 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888961) := ⟨Elkies28.K28Z022.datum932.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145378 : Fin 149155) 888961
    Elkies28.K28Z022.datum932.translatedRoot Elkies28.K28Z022.datum933.translatedRoot Elkies28.K28Z022.datum934.translatedRoot
    Elkies28.K28Z022.datum932.exponent Elkies28.K28Z022.datum933.exponent Elkies28.K28Z022.datum934.exponent
    Elkies28.K28Z022.datum932.root Elkies28.K28Z022.datum933.root Elkies28.K28Z022.datum934.root
    70349 70350 70351
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum932 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum932 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum932 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum933 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum933 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum933 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum934 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum934 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum934 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70351, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145378) =
      [(70349, 2), (70350, 2), (70351, 2)])

/-- Fully split scalar CSR row 145379, above 888967. -/
theorem row_145379 : ordinaryPi (FullData.A.row (145379 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888967) := ⟨Elkies28.K28Z022.datum935.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145379 : Fin 149155) 888967
    Elkies28.K28Z022.datum935.translatedRoot Elkies28.K28Z022.datum936.translatedRoot Elkies28.K28Z022.datum937.translatedRoot
    Elkies28.K28Z022.datum935.exponent Elkies28.K28Z022.datum936.exponent Elkies28.K28Z022.datum937.exponent
    Elkies28.K28Z022.datum935.root Elkies28.K28Z022.datum936.root Elkies28.K28Z022.datum937.root
    70352 70353 70354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum935 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum935 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum935 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum936 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum936 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum936 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum937 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum937 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum937 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145379) =
      [(70352, 2), (70353, 2), (70354, 2)])

/-- Fully split scalar CSR row 145380, above 888983. -/
theorem row_145380 : ordinaryPi (FullData.A.row (145380 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 888983) := ⟨Elkies28.K28Z022.datum938.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145380 : Fin 149155) 888983
    Elkies28.K28Z022.datum938.translatedRoot Elkies28.K28Z022.datum939.translatedRoot Elkies28.K28Z022.datum940.translatedRoot
    Elkies28.K28Z022.datum938.exponent Elkies28.K28Z022.datum939.exponent Elkies28.K28Z022.datum940.exponent
    Elkies28.K28Z022.datum938.root Elkies28.K28Z022.datum939.root Elkies28.K28Z022.datum940.root
    70355 70356 70357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum938 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum938 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum938 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum939 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum939 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum939 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum940 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum940 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum940 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145380) =
      [(70355, 2), (70356, 2), (70357, 2)])

/-- Fully split scalar CSR row 145381, above 889001. -/
theorem row_145381 : ordinaryPi (FullData.A.row (145381 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 889001) := ⟨Elkies28.K28Z022.datum941.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145381 : Fin 149155) 889001
    Elkies28.K28Z022.datum941.translatedRoot Elkies28.K28Z022.datum942.translatedRoot Elkies28.K28Z022.datum943.translatedRoot
    Elkies28.K28Z022.datum941.exponent Elkies28.K28Z022.datum942.exponent Elkies28.K28Z022.datum943.exponent
    Elkies28.K28Z022.datum941.root Elkies28.K28Z022.datum942.root Elkies28.K28Z022.datum943.root
    70358 70359 70360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum941 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum941 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum941 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum942 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum942 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum942 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum943 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum943 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum943 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145381) =
      [(70358, 2), (70359, 2), (70360, 2)])

/-- Fully split scalar CSR row 145382, above 889289. -/
theorem row_145382 : ordinaryPi (FullData.A.row (145382 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 889289) := ⟨Elkies28.K28Z022.datum956.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145382 : Fin 149155) 889289
    Elkies28.K28Z022.datum956.translatedRoot Elkies28.K28Z022.datum957.translatedRoot Elkies28.K28Z022.datum958.translatedRoot
    Elkies28.K28Z022.datum956.exponent Elkies28.K28Z022.datum957.exponent Elkies28.K28Z022.datum958.exponent
    Elkies28.K28Z022.datum956.root Elkies28.K28Z022.datum957.root Elkies28.K28Z022.datum958.root
    70373 70374 70375
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum956 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum956 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum956 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum957 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum957 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum957 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum958 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum958 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum958 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70375, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145382) =
      [(70373, 2), (70374, 2), (70375, 2)])

/-- Fully split scalar CSR row 145383, above 889309. -/
theorem row_145383 : ordinaryPi (FullData.A.row (145383 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 889309) := ⟨Elkies28.K28Z022.datum959.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145383 : Fin 149155) 889309
    Elkies28.K28Z022.datum959.translatedRoot Elkies28.K28Z022.datum960.translatedRoot Elkies28.K28Z022.datum961.translatedRoot
    Elkies28.K28Z022.datum959.exponent Elkies28.K28Z022.datum960.exponent Elkies28.K28Z022.datum961.exponent
    Elkies28.K28Z022.datum959.root Elkies28.K28Z022.datum960.root Elkies28.K28Z022.datum961.root
    70376 70377 70378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum959 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum959 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum959 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum960 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum960 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum960 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum961 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum961 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum961 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145383) =
      [(70376, 2), (70377, 2), (70378, 2)])

/-- Fully split scalar CSR row 145384, above 889367. -/
theorem row_145384 : ordinaryPi (FullData.A.row (145384 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 889367) := ⟨Elkies28.K28Z022.datum967.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145384 : Fin 149155) 889367
    Elkies28.K28Z022.datum967.translatedRoot Elkies28.K28Z022.datum968.translatedRoot Elkies28.K28Z022.datum969.translatedRoot
    Elkies28.K28Z022.datum967.exponent Elkies28.K28Z022.datum968.exponent Elkies28.K28Z022.datum969.exponent
    Elkies28.K28Z022.datum967.root Elkies28.K28Z022.datum968.root Elkies28.K28Z022.datum969.root
    70384 70385 70386
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum967 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum967 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum967 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum968 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum968 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum968 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum969 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum969 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum969 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70386, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145384) =
      [(70384, 2), (70385, 2), (70386, 2)])

/-- Fully split scalar CSR row 145385, above 889579. -/
theorem row_145385 : ordinaryPi (FullData.A.row (145385 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 889579) := ⟨Elkies28.K28Z022.datum978.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145385 : Fin 149155) 889579
    Elkies28.K28Z022.datum978.translatedRoot Elkies28.K28Z022.datum979.translatedRoot Elkies28.K28Z022.datum980.translatedRoot
    Elkies28.K28Z022.datum978.exponent Elkies28.K28Z022.datum979.exponent Elkies28.K28Z022.datum980.exponent
    Elkies28.K28Z022.datum978.root Elkies28.K28Z022.datum979.root Elkies28.K28Z022.datum980.root
    70395 70396 70397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum978 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum978 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum978 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum979 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum979 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum979 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum980 ∈ Elkies28.K28C351.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum980 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum980 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145385) =
      [(70395, 2), (70396, 2), (70397, 2)])

/-- Fully split scalar CSR row 145386, above 889687. -/
theorem row_145386 : ordinaryPi (FullData.A.row (145386 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 889687) := ⟨Elkies28.K28Z022.datum987.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145386 : Fin 149155) 889687
    Elkies28.K28Z022.datum987.translatedRoot Elkies28.K28Z022.datum988.translatedRoot Elkies28.K28Z022.datum989.translatedRoot
    Elkies28.K28Z022.datum987.exponent Elkies28.K28Z022.datum988.exponent Elkies28.K28Z022.datum989.exponent
    Elkies28.K28Z022.datum987.root Elkies28.K28Z022.datum988.root Elkies28.K28Z022.datum989.root
    70404 70405 70406
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum987 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum987 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum987 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum988 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum988 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum988 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum989 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum989 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum989 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70406, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145386) =
      [(70404, 2), (70405, 2), (70406, 2)])

/-- Fully split scalar CSR row 145387, above 889747. -/
theorem row_145387 : ordinaryPi (FullData.A.row (145387 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 889747) := ⟨Elkies28.K28Z022.datum993.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145387 : Fin 149155) 889747
    Elkies28.K28Z022.datum993.translatedRoot Elkies28.K28Z022.datum994.translatedRoot Elkies28.K28Z022.datum995.translatedRoot
    Elkies28.K28Z022.datum993.exponent Elkies28.K28Z022.datum994.exponent Elkies28.K28Z022.datum995.exponent
    Elkies28.K28Z022.datum993.root Elkies28.K28Z022.datum994.root Elkies28.K28Z022.datum995.root
    70410 70411 70412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum993 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum993 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum993 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum994 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum994 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum994 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum995 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum995 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum995 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145387) =
      [(70410, 2), (70411, 2), (70412, 2)])

/-- Fully split scalar CSR row 145388, above 889873. -/
theorem row_145388 : ordinaryPi (FullData.A.row (145388 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 889873) := ⟨Elkies28.K28Z022.datum997.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145388 : Fin 149155) 889873
    Elkies28.K28Z022.datum997.translatedRoot Elkies28.K28Z022.datum998.translatedRoot Elkies28.K28Z022.datum999.translatedRoot
    Elkies28.K28Z022.datum997.exponent Elkies28.K28Z022.datum998.exponent Elkies28.K28Z022.datum999.exponent
    Elkies28.K28Z022.datum997.root Elkies28.K28Z022.datum998.root Elkies28.K28Z022.datum999.root
    70414 70415 70416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum997 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum997 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum997 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum998 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum998 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum998 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum999 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum999 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum999 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145388) =
      [(70414, 2), (70415, 2), (70416, 2)])

/-- Fully split scalar CSR row 145389, above 889877. -/
theorem row_145389 : ordinaryPi (FullData.A.row (145389 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 889877) := ⟨Elkies28.K28Z023.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145389 : Fin 149155) 889877
    Elkies28.K28Z023.datum000.translatedRoot Elkies28.K28Z023.datum001.translatedRoot Elkies28.K28Z023.datum002.translatedRoot
    Elkies28.K28Z023.datum000.exponent Elkies28.K28Z023.datum001.exponent Elkies28.K28Z023.datum002.exponent
    Elkies28.K28Z023.datum000.root Elkies28.K28Z023.datum001.root Elkies28.K28Z023.datum002.root
    70417 70418 70419
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum000 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum000 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum000 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum001 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum001 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum001 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum002 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum002 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum002 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70419, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145389) =
      [(70417, 2), (70418, 2), (70419, 2)])

/-- Fully split scalar CSR row 145390, above 889879. -/
theorem row_145390 : ordinaryPi (FullData.A.row (145390 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 889879) := ⟨Elkies28.K28Z023.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145390 : Fin 149155) 889879
    Elkies28.K28Z023.datum003.translatedRoot Elkies28.K28Z023.datum004.translatedRoot Elkies28.K28Z023.datum005.translatedRoot
    Elkies28.K28Z023.datum003.exponent Elkies28.K28Z023.datum004.exponent Elkies28.K28Z023.datum005.exponent
    Elkies28.K28Z023.datum003.root Elkies28.K28Z023.datum004.root Elkies28.K28Z023.datum005.root
    70420 70421 70422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum003 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum003 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum003 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum004 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum004 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum004 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum005 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum005 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum005 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145390) =
      [(70420, 2), (70421, 2), (70422, 2)])

/-- Fully split scalar CSR row 145391, above 889891. -/
theorem row_145391 : ordinaryPi (FullData.A.row (145391 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 889891) := ⟨Elkies28.K28Z023.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145391 : Fin 149155) 889891
    Elkies28.K28Z023.datum006.translatedRoot Elkies28.K28Z023.datum007.translatedRoot Elkies28.K28Z023.datum008.translatedRoot
    Elkies28.K28Z023.datum006.exponent Elkies28.K28Z023.datum007.exponent Elkies28.K28Z023.datum008.exponent
    Elkies28.K28Z023.datum006.root Elkies28.K28Z023.datum007.root Elkies28.K28Z023.datum008.root
    70423 70424 70425
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum006 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum006 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum006 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum007 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum007 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum007 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum008 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum008 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum008 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70425, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145391) =
      [(70423, 2), (70424, 2), (70425, 2)])

/-- Fully split scalar CSR row 145392, above 889901. -/
theorem row_145392 : ordinaryPi (FullData.A.row (145392 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 889901) := ⟨Elkies28.K28Z023.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145392 : Fin 149155) 889901
    Elkies28.K28Z023.datum009.translatedRoot Elkies28.K28Z023.datum010.translatedRoot Elkies28.K28Z023.datum011.translatedRoot
    Elkies28.K28Z023.datum009.exponent Elkies28.K28Z023.datum010.exponent Elkies28.K28Z023.datum011.exponent
    Elkies28.K28Z023.datum009.root Elkies28.K28Z023.datum010.root Elkies28.K28Z023.datum011.root
    70426 70427 70428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum009 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum009 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum009 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum010 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum010 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum010 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum011 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum011 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum011 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145392) =
      [(70426, 2), (70427, 2), (70428, 2)])

/-- Fully split scalar CSR row 145393, above 889921. -/
theorem row_145393 : ordinaryPi (FullData.A.row (145393 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 889921) := ⟨Elkies28.K28Z023.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145393 : Fin 149155) 889921
    Elkies28.K28Z023.datum013.translatedRoot Elkies28.K28Z023.datum014.translatedRoot Elkies28.K28Z023.datum015.translatedRoot
    Elkies28.K28Z023.datum013.exponent Elkies28.K28Z023.datum014.exponent Elkies28.K28Z023.datum015.exponent
    Elkies28.K28Z023.datum013.root Elkies28.K28Z023.datum014.root Elkies28.K28Z023.datum015.root
    70430 70431 70432
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum013 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum013 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum013 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum014 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum014 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum014 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum015 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum015 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum015 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70432, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145393) =
      [(70430, 2), (70431, 2), (70432, 2)])

/-- Fully split scalar CSR row 145394, above 890063. -/
theorem row_145394 : ordinaryPi (FullData.A.row (145394 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 890063) := ⟨Elkies28.K28Z023.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145394 : Fin 149155) 890063
    Elkies28.K28Z023.datum023.translatedRoot Elkies28.K28Z023.datum024.translatedRoot Elkies28.K28Z023.datum025.translatedRoot
    Elkies28.K28Z023.datum023.exponent Elkies28.K28Z023.datum024.exponent Elkies28.K28Z023.datum025.exponent
    Elkies28.K28Z023.datum023.root Elkies28.K28Z023.datum024.root Elkies28.K28Z023.datum025.root
    70440 70441 70442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum023 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum023 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum023 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum024 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum024 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum024 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum025 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum025 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum025 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145394) =
      [(70440, 2), (70441, 2), (70442, 2)])

/-- Fully split scalar CSR row 145395, above 890107. -/
theorem row_145395 : ordinaryPi (FullData.A.row (145395 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 890107) := ⟨Elkies28.K28Z023.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145395 : Fin 149155) 890107
    Elkies28.K28Z023.datum026.translatedRoot Elkies28.K28Z023.datum027.translatedRoot Elkies28.K28Z023.datum028.translatedRoot
    Elkies28.K28Z023.datum026.exponent Elkies28.K28Z023.datum027.exponent Elkies28.K28Z023.datum028.exponent
    Elkies28.K28Z023.datum026.root Elkies28.K28Z023.datum027.root Elkies28.K28Z023.datum028.root
    70443 70444 70445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum026 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum026 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum026 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum027 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum027 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum027 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum028 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum028 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum028 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145395) =
      [(70443, 2), (70444, 2), (70445, 2)])

/-- Fully split scalar CSR row 145396, above 890287. -/
theorem row_145396 : ordinaryPi (FullData.A.row (145396 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 890287) := ⟨Elkies28.K28Z023.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145396 : Fin 149155) 890287
    Elkies28.K28Z023.datum035.translatedRoot Elkies28.K28Z023.datum036.translatedRoot Elkies28.K28Z023.datum037.translatedRoot
    Elkies28.K28Z023.datum035.exponent Elkies28.K28Z023.datum036.exponent Elkies28.K28Z023.datum037.exponent
    Elkies28.K28Z023.datum035.root Elkies28.K28Z023.datum036.root Elkies28.K28Z023.datum037.root
    70452 70453 70454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum035 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum035 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum035 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum036 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum036 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum036 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum037 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum037 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum037 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145396) =
      [(70452, 2), (70453, 2), (70454, 2)])

/-- Fully split scalar CSR row 145397, above 890371. -/
theorem row_145397 : ordinaryPi (FullData.A.row (145397 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 890371) := ⟨Elkies28.K28Z023.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145397 : Fin 149155) 890371
    Elkies28.K28Z023.datum041.translatedRoot Elkies28.K28Z023.datum042.translatedRoot Elkies28.K28Z023.datum043.translatedRoot
    Elkies28.K28Z023.datum041.exponent Elkies28.K28Z023.datum042.exponent Elkies28.K28Z023.datum043.exponent
    Elkies28.K28Z023.datum041.root Elkies28.K28Z023.datum042.root Elkies28.K28Z023.datum043.root
    70458 70459 70460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum041 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum041 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum041 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum042 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum042 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum042 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum043 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum043 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum043 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145397) =
      [(70458, 2), (70459, 2), (70460, 2)])

/-- Fully split scalar CSR row 145398, above 890419. -/
theorem row_145398 : ordinaryPi (FullData.A.row (145398 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 890419) := ⟨Elkies28.K28Z023.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145398 : Fin 149155) 890419
    Elkies28.K28Z023.datum044.translatedRoot Elkies28.K28Z023.datum045.translatedRoot Elkies28.K28Z023.datum046.translatedRoot
    Elkies28.K28Z023.datum044.exponent Elkies28.K28Z023.datum045.exponent Elkies28.K28Z023.datum046.exponent
    Elkies28.K28Z023.datum044.root Elkies28.K28Z023.datum045.root Elkies28.K28Z023.datum046.root
    70461 70462 70463
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum044 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum044 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum044 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum045 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum045 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum045 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum046 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum046 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum046 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70463, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145398) =
      [(70461, 2), (70462, 2), (70463, 2)])

/-- Fully split scalar CSR row 145399, above 890437. -/
theorem row_145399 : ordinaryPi (FullData.A.row (145399 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 890437) := ⟨Elkies28.K28Z023.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145399 : Fin 149155) 890437
    Elkies28.K28Z023.datum048.translatedRoot Elkies28.K28Z023.datum049.translatedRoot Elkies28.K28Z023.datum050.translatedRoot
    Elkies28.K28Z023.datum048.exponent Elkies28.K28Z023.datum049.exponent Elkies28.K28Z023.datum050.exponent
    Elkies28.K28Z023.datum048.root Elkies28.K28Z023.datum049.root Elkies28.K28Z023.datum050.root
    70465 70466 70467
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum048 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum048 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum048 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum049 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum049 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum049 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum050 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum050 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum050 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70467, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145399) =
      [(70465, 2), (70466, 2), (70467, 2)])

/-- Fully split scalar CSR row 145400, above 890671. -/
theorem row_145400 : ordinaryPi (FullData.A.row (145400 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 890671) := ⟨Elkies28.K28Z023.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145400 : Fin 149155) 890671
    Elkies28.K28Z023.datum058.translatedRoot Elkies28.K28Z023.datum059.translatedRoot Elkies28.K28Z023.datum060.translatedRoot
    Elkies28.K28Z023.datum058.exponent Elkies28.K28Z023.datum059.exponent Elkies28.K28Z023.datum060.exponent
    Elkies28.K28Z023.datum058.root Elkies28.K28Z023.datum059.root Elkies28.K28Z023.datum060.root
    70475 70476 70477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum058 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum058 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum058 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum059 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum059 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum059 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum060 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum060 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum060 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145400) =
      [(70475, 2), (70476, 2), (70477, 2)])

/-- Fully split scalar CSR row 145401, above 890711. -/
theorem row_145401 : ordinaryPi (FullData.A.row (145401 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 890711) := ⟨Elkies28.K28Z023.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145401 : Fin 149155) 890711
    Elkies28.K28Z023.datum062.translatedRoot Elkies28.K28Z023.datum063.translatedRoot Elkies28.K28Z023.datum064.translatedRoot
    Elkies28.K28Z023.datum062.exponent Elkies28.K28Z023.datum063.exponent Elkies28.K28Z023.datum064.exponent
    Elkies28.K28Z023.datum062.root Elkies28.K28Z023.datum063.root Elkies28.K28Z023.datum064.root
    70479 70480 70481
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum062 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum062 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum062 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum063 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum063 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum063 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum064 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum064 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum064 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70481, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145401) =
      [(70479, 2), (70480, 2), (70481, 2)])

/-- Fully split scalar CSR row 145402, above 890761. -/
theorem row_145402 : ordinaryPi (FullData.A.row (145402 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 890761) := ⟨Elkies28.K28Z023.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145402 : Fin 149155) 890761
    Elkies28.K28Z023.datum066.translatedRoot Elkies28.K28Z023.datum067.translatedRoot Elkies28.K28Z023.datum068.translatedRoot
    Elkies28.K28Z023.datum066.exponent Elkies28.K28Z023.datum067.exponent Elkies28.K28Z023.datum068.exponent
    Elkies28.K28Z023.datum066.root Elkies28.K28Z023.datum067.root Elkies28.K28Z023.datum068.root
    70483 70484 70485
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum066 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum066 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum066 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum067 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum067 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum067 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum068 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum068 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum068 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70485, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145402) =
      [(70483, 2), (70484, 2), (70485, 2)])

/-- Fully split scalar CSR row 145403, above 890833. -/
theorem row_145403 : ordinaryPi (FullData.A.row (145403 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 890833) := ⟨Elkies28.K28Z023.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145403 : Fin 149155) 890833
    Elkies28.K28Z023.datum071.translatedRoot Elkies28.K28Z023.datum072.translatedRoot Elkies28.K28Z023.datum073.translatedRoot
    Elkies28.K28Z023.datum071.exponent Elkies28.K28Z023.datum072.exponent Elkies28.K28Z023.datum073.exponent
    Elkies28.K28Z023.datum071.root Elkies28.K28Z023.datum072.root Elkies28.K28Z023.datum073.root
    70488 70489 70490
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum071 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum071 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum071 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum072 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum072 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum072 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum073 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum073 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum073 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70490, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145403) =
      [(70488, 2), (70489, 2), (70490, 2)])

/-- Fully split scalar CSR row 145404, above 890969. -/
theorem row_145404 : ordinaryPi (FullData.A.row (145404 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 890969) := ⟨Elkies28.K28Z023.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145404 : Fin 149155) 890969
    Elkies28.K28Z023.datum079.translatedRoot Elkies28.K28Z023.datum080.translatedRoot Elkies28.K28Z023.datum081.translatedRoot
    Elkies28.K28Z023.datum079.exponent Elkies28.K28Z023.datum080.exponent Elkies28.K28Z023.datum081.exponent
    Elkies28.K28Z023.datum079.root Elkies28.K28Z023.datum080.root Elkies28.K28Z023.datum081.root
    70496 70497 70498
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum079 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum079 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum079 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum080 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum080 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum080 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum081 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum081 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum081 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70498, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145404) =
      [(70496, 2), (70497, 2), (70498, 2)])

/-- Fully split scalar CSR row 145405, above 890999. -/
theorem row_145405 : ordinaryPi (FullData.A.row (145405 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 890999) := ⟨Elkies28.K28Z023.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145405 : Fin 149155) 890999
    Elkies28.K28Z023.datum082.translatedRoot Elkies28.K28Z023.datum083.translatedRoot Elkies28.K28Z023.datum084.translatedRoot
    Elkies28.K28Z023.datum082.exponent Elkies28.K28Z023.datum083.exponent Elkies28.K28Z023.datum084.exponent
    Elkies28.K28Z023.datum082.root Elkies28.K28Z023.datum083.root Elkies28.K28Z023.datum084.root
    70499 70500 70501
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum082 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum082 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum082 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum083 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum083 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum083 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum084 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum084 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum084 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70501, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145405) =
      [(70499, 2), (70500, 2), (70501, 2)])

/-- Fully split scalar CSR row 145406, above 891001. -/
theorem row_145406 : ordinaryPi (FullData.A.row (145406 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 891001) := ⟨Elkies28.K28Z023.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145406 : Fin 149155) 891001
    Elkies28.K28Z023.datum085.translatedRoot Elkies28.K28Z023.datum086.translatedRoot Elkies28.K28Z023.datum087.translatedRoot
    Elkies28.K28Z023.datum085.exponent Elkies28.K28Z023.datum086.exponent Elkies28.K28Z023.datum087.exponent
    Elkies28.K28Z023.datum085.root Elkies28.K28Z023.datum086.root Elkies28.K28Z023.datum087.root
    70502 70503 70504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum085 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum085 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum085 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum086 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum086 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum086 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum087 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum087 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum087 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145406) =
      [(70502, 2), (70503, 2), (70504, 2)])

/-- Fully split scalar CSR row 145407, above 891161. -/
theorem row_145407 : ordinaryPi (FullData.A.row (145407 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 891161) := ⟨Elkies28.K28Z023.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145407 : Fin 149155) 891161
    Elkies28.K28Z023.datum094.translatedRoot Elkies28.K28Z023.datum095.translatedRoot Elkies28.K28Z023.datum096.translatedRoot
    Elkies28.K28Z023.datum094.exponent Elkies28.K28Z023.datum095.exponent Elkies28.K28Z023.datum096.exponent
    Elkies28.K28Z023.datum094.root Elkies28.K28Z023.datum095.root Elkies28.K28Z023.datum096.root
    70511 70512 70513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum094 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum094 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum094 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum095 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum095 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum095 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum096 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum096 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum096 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145407) =
      [(70511, 2), (70512, 2), (70513, 2)])

/-- Fully split scalar CSR row 145408, above 891349. -/
theorem row_145408 : ordinaryPi (FullData.A.row (145408 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 891349) := ⟨Elkies28.K28Z023.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145408 : Fin 149155) 891349
    Elkies28.K28Z023.datum105.translatedRoot Elkies28.K28Z023.datum106.translatedRoot Elkies28.K28Z023.datum107.translatedRoot
    Elkies28.K28Z023.datum105.exponent Elkies28.K28Z023.datum106.exponent Elkies28.K28Z023.datum107.exponent
    Elkies28.K28Z023.datum105.root Elkies28.K28Z023.datum106.root Elkies28.K28Z023.datum107.root
    70522 70523 70524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum105 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum105 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum105 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum106 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum106 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum106 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum107 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum107 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum107 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145408) =
      [(70522, 2), (70523, 2), (70524, 2)])

/-- Fully split scalar CSR row 145409, above 891389. -/
theorem row_145409 : ordinaryPi (FullData.A.row (145409 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 891389) := ⟨Elkies28.K28Z023.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145409 : Fin 149155) 891389
    Elkies28.K28Z023.datum108.translatedRoot Elkies28.K28Z023.datum109.translatedRoot Elkies28.K28Z023.datum110.translatedRoot
    Elkies28.K28Z023.datum108.exponent Elkies28.K28Z023.datum109.exponent Elkies28.K28Z023.datum110.exponent
    Elkies28.K28Z023.datum108.root Elkies28.K28Z023.datum109.root Elkies28.K28Z023.datum110.root
    70525 70526 70527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum108 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum108 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum108 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum109 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum109 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum109 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum110 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum110 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum110 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145409) =
      [(70525, 2), (70526, 2), (70527, 2)])

/-- Fully split scalar CSR row 145410, above 891391. -/
theorem row_145410 : ordinaryPi (FullData.A.row (145410 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 891391) := ⟨Elkies28.K28Z023.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145410 : Fin 149155) 891391
    Elkies28.K28Z023.datum111.translatedRoot Elkies28.K28Z023.datum112.translatedRoot Elkies28.K28Z023.datum113.translatedRoot
    Elkies28.K28Z023.datum111.exponent Elkies28.K28Z023.datum112.exponent Elkies28.K28Z023.datum113.exponent
    Elkies28.K28Z023.datum111.root Elkies28.K28Z023.datum112.root Elkies28.K28Z023.datum113.root
    70528 70529 70530
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum111 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum111 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum111 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum112 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum112 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum112 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum113 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum113 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum113 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70530, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145410) =
      [(70528, 2), (70529, 2), (70530, 2)])

/-- Fully split scalar CSR row 145411, above 891421. -/
theorem row_145411 : ordinaryPi (FullData.A.row (145411 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 891421) := ⟨Elkies28.K28Z023.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145411 : Fin 149155) 891421
    Elkies28.K28Z023.datum114.translatedRoot Elkies28.K28Z023.datum115.translatedRoot Elkies28.K28Z023.datum116.translatedRoot
    Elkies28.K28Z023.datum114.exponent Elkies28.K28Z023.datum115.exponent Elkies28.K28Z023.datum116.exponent
    Elkies28.K28Z023.datum114.root Elkies28.K28Z023.datum115.root Elkies28.K28Z023.datum116.root
    70531 70532 70533
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum114 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum114 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum114 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum115 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum115 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum115 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum116 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum116 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum116 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70533, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145411) =
      [(70531, 2), (70532, 2), (70533, 2)])

/-- Fully split scalar CSR row 145412, above 891521. -/
theorem row_145412 : ordinaryPi (FullData.A.row (145412 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 891521) := ⟨Elkies28.K28Z023.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145412 : Fin 149155) 891521
    Elkies28.K28Z023.datum121.translatedRoot Elkies28.K28Z023.datum122.translatedRoot Elkies28.K28Z023.datum123.translatedRoot
    Elkies28.K28Z023.datum121.exponent Elkies28.K28Z023.datum122.exponent Elkies28.K28Z023.datum123.exponent
    Elkies28.K28Z023.datum121.root Elkies28.K28Z023.datum122.root Elkies28.K28Z023.datum123.root
    70538 70539 70540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum121 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum121 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum121 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum122 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum122 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum122 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum123 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum123 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum123 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145412) =
      [(70538, 2), (70539, 2), (70540, 2)])

/-- Fully split scalar CSR row 145413, above 891577. -/
theorem row_145413 : ordinaryPi (FullData.A.row (145413 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 891577) := ⟨Elkies28.K28Z023.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145413 : Fin 149155) 891577
    Elkies28.K28Z023.datum129.translatedRoot Elkies28.K28Z023.datum130.translatedRoot Elkies28.K28Z023.datum131.translatedRoot
    Elkies28.K28Z023.datum129.exponent Elkies28.K28Z023.datum130.exponent Elkies28.K28Z023.datum131.exponent
    Elkies28.K28Z023.datum129.root Elkies28.K28Z023.datum130.root Elkies28.K28Z023.datum131.root
    70546 70547 70548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum129 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum129 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum129 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum130 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum130 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum130 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum131 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum131 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum131 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145413) =
      [(70546, 2), (70547, 2), (70548, 2)])

/-- Fully split scalar CSR row 145414, above 891587. -/
theorem row_145414 : ordinaryPi (FullData.A.row (145414 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 891587) := ⟨Elkies28.K28Z023.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145414 : Fin 149155) 891587
    Elkies28.K28Z023.datum132.translatedRoot Elkies28.K28Z023.datum133.translatedRoot Elkies28.K28Z023.datum134.translatedRoot
    Elkies28.K28Z023.datum132.exponent Elkies28.K28Z023.datum133.exponent Elkies28.K28Z023.datum134.exponent
    Elkies28.K28Z023.datum132.root Elkies28.K28Z023.datum133.root Elkies28.K28Z023.datum134.root
    70549 70550 70551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum132 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum132 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum132 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum133 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum133 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum133 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum134 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum134 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum134 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145414) =
      [(70549, 2), (70550, 2), (70551, 2)])

/-- Fully split scalar CSR row 145415, above 891593. -/
theorem row_145415 : ordinaryPi (FullData.A.row (145415 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 891593) := ⟨Elkies28.K28Z023.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145415 : Fin 149155) 891593
    Elkies28.K28Z023.datum135.translatedRoot Elkies28.K28Z023.datum136.translatedRoot Elkies28.K28Z023.datum137.translatedRoot
    Elkies28.K28Z023.datum135.exponent Elkies28.K28Z023.datum136.exponent Elkies28.K28Z023.datum137.exponent
    Elkies28.K28Z023.datum135.root Elkies28.K28Z023.datum136.root Elkies28.K28Z023.datum137.root
    70552 70553 70554
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum135 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum135 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum135 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum136 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum136 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum136 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum137 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum137 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum137 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70554, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145415) =
      [(70552, 2), (70553, 2), (70554, 2)])

/-- Fully split scalar CSR row 145416, above 891677. -/
theorem row_145416 : ordinaryPi (FullData.A.row (145416 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 891677) := ⟨Elkies28.K28Z023.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145416 : Fin 149155) 891677
    Elkies28.K28Z023.datum140.translatedRoot Elkies28.K28Z023.datum141.translatedRoot Elkies28.K28Z023.datum142.translatedRoot
    Elkies28.K28Z023.datum140.exponent Elkies28.K28Z023.datum141.exponent Elkies28.K28Z023.datum142.exponent
    Elkies28.K28Z023.datum140.root Elkies28.K28Z023.datum141.root Elkies28.K28Z023.datum142.root
    70557 70558 70559
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum140 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum140 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum140 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum141 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum141 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum141 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum142 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum142 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum142 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70559, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145416) =
      [(70557, 2), (70558, 2), (70559, 2)])

/-- Fully split scalar CSR row 145417, above 891707. -/
theorem row_145417 : ordinaryPi (FullData.A.row (145417 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 891707) := ⟨Elkies28.K28Z023.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145417 : Fin 149155) 891707
    Elkies28.K28Z023.datum143.translatedRoot Elkies28.K28Z023.datum144.translatedRoot Elkies28.K28Z023.datum145.translatedRoot
    Elkies28.K28Z023.datum143.exponent Elkies28.K28Z023.datum144.exponent Elkies28.K28Z023.datum145.exponent
    Elkies28.K28Z023.datum143.root Elkies28.K28Z023.datum144.root Elkies28.K28Z023.datum145.root
    70560 70561 70562
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum143 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum143 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum143 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum144 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum144 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum144 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum145 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum145 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum145 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70562, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145417) =
      [(70560, 2), (70561, 2), (70562, 2)])

/-- Fully split scalar CSR row 145418, above 891809. -/
theorem row_145418 : ordinaryPi (FullData.A.row (145418 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 891809) := ⟨Elkies28.K28Z023.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145418 : Fin 149155) 891809
    Elkies28.K28Z023.datum150.translatedRoot Elkies28.K28Z023.datum151.translatedRoot Elkies28.K28Z023.datum152.translatedRoot
    Elkies28.K28Z023.datum150.exponent Elkies28.K28Z023.datum151.exponent Elkies28.K28Z023.datum152.exponent
    Elkies28.K28Z023.datum150.root Elkies28.K28Z023.datum151.root Elkies28.K28Z023.datum152.root
    70567 70568 70569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum150 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum150 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum150 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum151 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum151 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum151 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum152 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum152 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum152 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145418) =
      [(70567, 2), (70568, 2), (70569, 2)])

/-- Fully split scalar CSR row 145419, above 891893. -/
theorem row_145419 : ordinaryPi (FullData.A.row (145419 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 891893) := ⟨Elkies28.K28Z023.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145419 : Fin 149155) 891893
    Elkies28.K28Z023.datum159.translatedRoot Elkies28.K28Z023.datum160.translatedRoot Elkies28.K28Z023.datum161.translatedRoot
    Elkies28.K28Z023.datum159.exponent Elkies28.K28Z023.datum160.exponent Elkies28.K28Z023.datum161.exponent
    Elkies28.K28Z023.datum159.root Elkies28.K28Z023.datum160.root Elkies28.K28Z023.datum161.root
    70576 70577 70578
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum159 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum159 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum159 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum160 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum160 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum160 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum161 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum161 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum161 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70578, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145419) =
      [(70576, 2), (70577, 2), (70578, 2)])

/-- Fully split scalar CSR row 145420, above 891991. -/
theorem row_145420 : ordinaryPi (FullData.A.row (145420 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 891991) := ⟨Elkies28.K28Z023.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145420 : Fin 149155) 891991
    Elkies28.K28Z023.datum166.translatedRoot Elkies28.K28Z023.datum167.translatedRoot Elkies28.K28Z023.datum168.translatedRoot
    Elkies28.K28Z023.datum166.exponent Elkies28.K28Z023.datum167.exponent Elkies28.K28Z023.datum168.exponent
    Elkies28.K28Z023.datum166.root Elkies28.K28Z023.datum167.root Elkies28.K28Z023.datum168.root
    70583 70584 70585
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum166 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum166 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum166 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum167 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum167 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum167 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum168 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum168 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum168 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70585, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145420) =
      [(70583, 2), (70584, 2), (70585, 2)])

/-- Fully split scalar CSR row 145421, above 892093. -/
theorem row_145421 : ordinaryPi (FullData.A.row (145421 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 892093) := ⟨Elkies28.K28Z023.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145421 : Fin 149155) 892093
    Elkies28.K28Z023.datum176.translatedRoot Elkies28.K28Z023.datum177.translatedRoot Elkies28.K28Z023.datum178.translatedRoot
    Elkies28.K28Z023.datum176.exponent Elkies28.K28Z023.datum177.exponent Elkies28.K28Z023.datum178.exponent
    Elkies28.K28Z023.datum176.root Elkies28.K28Z023.datum177.root Elkies28.K28Z023.datum178.root
    70593 70594 70595
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum176 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum176 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum176 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum177 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum177 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum177 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum178 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum178 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum178 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70595, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145421) =
      [(70593, 2), (70594, 2), (70595, 2)])

/-- Fully split scalar CSR row 145422, above 892141. -/
theorem row_145422 : ordinaryPi (FullData.A.row (145422 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 892141) := ⟨Elkies28.K28Z023.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145422 : Fin 149155) 892141
    Elkies28.K28Z023.datum180.translatedRoot Elkies28.K28Z023.datum181.translatedRoot Elkies28.K28Z023.datum182.translatedRoot
    Elkies28.K28Z023.datum180.exponent Elkies28.K28Z023.datum181.exponent Elkies28.K28Z023.datum182.exponent
    Elkies28.K28Z023.datum180.root Elkies28.K28Z023.datum181.root Elkies28.K28Z023.datum182.root
    70597 70598 70599
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum180 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum180 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum180 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum181 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum181 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum181 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum182 ∈ Elkies28.K28C352.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum182 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum182 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70599, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145422) =
      [(70597, 2), (70598, 2), (70599, 2)])

/-- Fully split scalar CSR row 145423, above 892237. -/
theorem row_145423 : ordinaryPi (FullData.A.row (145423 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 892237) := ⟨Elkies28.K28Z023.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145423 : Fin 149155) 892237
    Elkies28.K28Z023.datum188.translatedRoot Elkies28.K28Z023.datum189.translatedRoot Elkies28.K28Z023.datum190.translatedRoot
    Elkies28.K28Z023.datum188.exponent Elkies28.K28Z023.datum189.exponent Elkies28.K28Z023.datum190.exponent
    Elkies28.K28Z023.datum188.root Elkies28.K28Z023.datum189.root Elkies28.K28Z023.datum190.root
    70605 70606 70607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum188 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum188 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum188 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum189 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum189 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum189 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum190 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum190 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum190 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145423) =
      [(70605, 2), (70606, 2), (70607, 2)])

/-- Fully split scalar CSR row 145424, above 892291. -/
theorem row_145424 : ordinaryPi (FullData.A.row (145424 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 892291) := ⟨Elkies28.K28Z023.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145424 : Fin 149155) 892291
    Elkies28.K28Z023.datum195.translatedRoot Elkies28.K28Z023.datum196.translatedRoot Elkies28.K28Z023.datum197.translatedRoot
    Elkies28.K28Z023.datum195.exponent Elkies28.K28Z023.datum196.exponent Elkies28.K28Z023.datum197.exponent
    Elkies28.K28Z023.datum195.root Elkies28.K28Z023.datum196.root Elkies28.K28Z023.datum197.root
    70612 70613 70614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum195 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum195 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum195 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum196 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum196 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum196 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum197 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum197 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum197 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145424) =
      [(70612, 2), (70613, 2), (70614, 2)])

/-- Fully split scalar CSR row 145425, above 892643. -/
theorem row_145425 : ordinaryPi (FullData.A.row (145425 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 892643) := ⟨Elkies28.K28Z023.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145425 : Fin 149155) 892643
    Elkies28.K28Z023.datum210.translatedRoot Elkies28.K28Z023.datum211.translatedRoot Elkies28.K28Z023.datum212.translatedRoot
    Elkies28.K28Z023.datum210.exponent Elkies28.K28Z023.datum211.exponent Elkies28.K28Z023.datum212.exponent
    Elkies28.K28Z023.datum210.root Elkies28.K28Z023.datum211.root Elkies28.K28Z023.datum212.root
    70627 70628 70629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum210 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum210 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum210 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum211 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum211 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum211 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum212 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum212 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum212 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145425) =
      [(70627, 2), (70628, 2), (70629, 2)])

/-- Fully split scalar CSR row 145426, above 892763. -/
theorem row_145426 : ordinaryPi (FullData.A.row (145426 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 892763) := ⟨Elkies28.K28Z023.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145426 : Fin 149155) 892763
    Elkies28.K28Z023.datum216.translatedRoot Elkies28.K28Z023.datum217.translatedRoot Elkies28.K28Z023.datum218.translatedRoot
    Elkies28.K28Z023.datum216.exponent Elkies28.K28Z023.datum217.exponent Elkies28.K28Z023.datum218.exponent
    Elkies28.K28Z023.datum216.root Elkies28.K28Z023.datum217.root Elkies28.K28Z023.datum218.root
    70633 70634 70635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum216 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum216 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum216 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum217 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum217 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum217 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum218 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum218 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum218 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145426) =
      [(70633, 2), (70634, 2), (70635, 2)])

/-- Fully split scalar CSR row 145427, above 892817. -/
theorem row_145427 : ordinaryPi (FullData.A.row (145427 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 892817) := ⟨Elkies28.K28Z023.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145427 : Fin 149155) 892817
    Elkies28.K28Z023.datum222.translatedRoot Elkies28.K28Z023.datum223.translatedRoot Elkies28.K28Z023.datum224.translatedRoot
    Elkies28.K28Z023.datum222.exponent Elkies28.K28Z023.datum223.exponent Elkies28.K28Z023.datum224.exponent
    Elkies28.K28Z023.datum222.root Elkies28.K28Z023.datum223.root Elkies28.K28Z023.datum224.root
    70639 70640 70641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum222 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum222 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum222 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum223 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum223 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum223 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum224 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum224 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum224 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145427) =
      [(70639, 2), (70640, 2), (70641, 2)])

/-- Fully split scalar CSR row 145428, above 892901. -/
theorem row_145428 : ordinaryPi (FullData.A.row (145428 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 892901) := ⟨Elkies28.K28Z023.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145428 : Fin 149155) 892901
    Elkies28.K28Z023.datum227.translatedRoot Elkies28.K28Z023.datum228.translatedRoot Elkies28.K28Z023.datum229.translatedRoot
    Elkies28.K28Z023.datum227.exponent Elkies28.K28Z023.datum228.exponent Elkies28.K28Z023.datum229.exponent
    Elkies28.K28Z023.datum227.root Elkies28.K28Z023.datum228.root Elkies28.K28Z023.datum229.root
    70644 70645 70646
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum227 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum227 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum227 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum228 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum228 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum228 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum229 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum229 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum229 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70646, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145428) =
      [(70644, 2), (70645, 2), (70646, 2)])

/-- Fully split scalar CSR row 145429, above 892987. -/
theorem row_145429 : ordinaryPi (FullData.A.row (145429 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 892987) := ⟨Elkies28.K28Z023.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145429 : Fin 149155) 892987
    Elkies28.K28Z023.datum232.translatedRoot Elkies28.K28Z023.datum233.translatedRoot Elkies28.K28Z023.datum234.translatedRoot
    Elkies28.K28Z023.datum232.exponent Elkies28.K28Z023.datum233.exponent Elkies28.K28Z023.datum234.exponent
    Elkies28.K28Z023.datum232.root Elkies28.K28Z023.datum233.root Elkies28.K28Z023.datum234.root
    70649 70650 70651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum232 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum232 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum232 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum233 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum233 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum233 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum234 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum234 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum234 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145429) =
      [(70649, 2), (70650, 2), (70651, 2)])

/-- Fully split scalar CSR row 145430, above 893161. -/
theorem row_145430 : ordinaryPi (FullData.A.row (145430 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 893161) := ⟨Elkies28.K28Z023.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145430 : Fin 149155) 893161
    Elkies28.K28Z023.datum245.translatedRoot Elkies28.K28Z023.datum246.translatedRoot Elkies28.K28Z023.datum247.translatedRoot
    Elkies28.K28Z023.datum245.exponent Elkies28.K28Z023.datum246.exponent Elkies28.K28Z023.datum247.exponent
    Elkies28.K28Z023.datum245.root Elkies28.K28Z023.datum246.root Elkies28.K28Z023.datum247.root
    70662 70663 70664
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum245 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum245 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum245 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum246 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum246 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum246 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum247 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum247 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum247 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70664, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145430) =
      [(70662, 2), (70663, 2), (70664, 2)])

/-- Fully split scalar CSR row 145431, above 893339. -/
theorem row_145431 : ordinaryPi (FullData.A.row (145431 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 893339) := ⟨Elkies28.K28Z023.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145431 : Fin 149155) 893339
    Elkies28.K28Z023.datum252.translatedRoot Elkies28.K28Z023.datum253.translatedRoot Elkies28.K28Z023.datum254.translatedRoot
    Elkies28.K28Z023.datum252.exponent Elkies28.K28Z023.datum253.exponent Elkies28.K28Z023.datum254.exponent
    Elkies28.K28Z023.datum252.root Elkies28.K28Z023.datum253.root Elkies28.K28Z023.datum254.root
    70669 70670 70671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum252 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum252 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum252 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum253 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum253 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum253 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum254 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum254 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum254 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145431) =
      [(70669, 2), (70670, 2), (70671, 2)])

/-- Fully split scalar CSR row 145432, above 893363. -/
theorem row_145432 : ordinaryPi (FullData.A.row (145432 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 893363) := ⟨Elkies28.K28Z023.datum255.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145432 : Fin 149155) 893363
    Elkies28.K28Z023.datum255.translatedRoot Elkies28.K28Z023.datum256.translatedRoot Elkies28.K28Z023.datum257.translatedRoot
    Elkies28.K28Z023.datum255.exponent Elkies28.K28Z023.datum256.exponent Elkies28.K28Z023.datum257.exponent
    Elkies28.K28Z023.datum255.root Elkies28.K28Z023.datum256.root Elkies28.K28Z023.datum257.root
    70672 70673 70674
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum255 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum255 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum255 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum256 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum256 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum256 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum257 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum257 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum257 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70674, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145432) =
      [(70672, 2), (70673, 2), (70674, 2)])

/-- Fully split scalar CSR row 145433, above 893489. -/
theorem row_145433 : ordinaryPi (FullData.A.row (145433 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 893489) := ⟨Elkies28.K28Z023.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145433 : Fin 149155) 893489
    Elkies28.K28Z023.datum261.translatedRoot Elkies28.K28Z023.datum262.translatedRoot Elkies28.K28Z023.datum263.translatedRoot
    Elkies28.K28Z023.datum261.exponent Elkies28.K28Z023.datum262.exponent Elkies28.K28Z023.datum263.exponent
    Elkies28.K28Z023.datum261.root Elkies28.K28Z023.datum262.root Elkies28.K28Z023.datum263.root
    70678 70679 70680
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum261 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum261 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum261 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum262 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum262 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum262 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum263 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum263 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum263 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70680, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145433) =
      [(70678, 2), (70679, 2), (70680, 2)])

/-- Fully split scalar CSR row 145434, above 893567. -/
theorem row_145434 : ordinaryPi (FullData.A.row (145434 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 893567) := ⟨Elkies28.K28Z023.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145434 : Fin 149155) 893567
    Elkies28.K28Z023.datum267.translatedRoot Elkies28.K28Z023.datum268.translatedRoot Elkies28.K28Z023.datum269.translatedRoot
    Elkies28.K28Z023.datum267.exponent Elkies28.K28Z023.datum268.exponent Elkies28.K28Z023.datum269.exponent
    Elkies28.K28Z023.datum267.root Elkies28.K28Z023.datum268.root Elkies28.K28Z023.datum269.root
    70684 70685 70686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum267 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum267 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum267 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum268 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum268 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum268 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum269 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum269 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum269 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145434) =
      [(70684, 2), (70685, 2), (70686, 2)])

/-- Fully split scalar CSR row 145435, above 893671. -/
theorem row_145435 : ordinaryPi (FullData.A.row (145435 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 893671) := ⟨Elkies28.K28Z023.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145435 : Fin 149155) 893671
    Elkies28.K28Z023.datum273.translatedRoot Elkies28.K28Z023.datum274.translatedRoot Elkies28.K28Z023.datum275.translatedRoot
    Elkies28.K28Z023.datum273.exponent Elkies28.K28Z023.datum274.exponent Elkies28.K28Z023.datum275.exponent
    Elkies28.K28Z023.datum273.root Elkies28.K28Z023.datum274.root Elkies28.K28Z023.datum275.root
    70690 70691 70692
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum273 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum273 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum273 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum274 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum274 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum274 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum275 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum275 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum275 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70692, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145435) =
      [(70690, 2), (70691, 2), (70692, 2)])

/-- Fully split scalar CSR row 145436, above 893797. -/
theorem row_145436 : ordinaryPi (FullData.A.row (145436 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 893797) := ⟨Elkies28.K28Z023.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145436 : Fin 149155) 893797
    Elkies28.K28Z023.datum279.translatedRoot Elkies28.K28Z023.datum280.translatedRoot Elkies28.K28Z023.datum281.translatedRoot
    Elkies28.K28Z023.datum279.exponent Elkies28.K28Z023.datum280.exponent Elkies28.K28Z023.datum281.exponent
    Elkies28.K28Z023.datum279.root Elkies28.K28Z023.datum280.root Elkies28.K28Z023.datum281.root
    70696 70697 70698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum279 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum279 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum279 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum280 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum280 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum280 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum281 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum281 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum281 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145436) =
      [(70696, 2), (70697, 2), (70698, 2)])

/-- Fully split scalar CSR row 145437, above 893999. -/
theorem row_145437 : ordinaryPi (FullData.A.row (145437 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 893999) := ⟨Elkies28.K28Z023.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145437 : Fin 149155) 893999
    Elkies28.K28Z023.datum289.translatedRoot Elkies28.K28Z023.datum290.translatedRoot Elkies28.K28Z023.datum291.translatedRoot
    Elkies28.K28Z023.datum289.exponent Elkies28.K28Z023.datum290.exponent Elkies28.K28Z023.datum291.exponent
    Elkies28.K28Z023.datum289.root Elkies28.K28Z023.datum290.root Elkies28.K28Z023.datum291.root
    70706 70707 70708
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum289 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum289 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum289 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum290 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum290 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum290 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum291 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum291 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum291 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70708, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145437) =
      [(70706, 2), (70707, 2), (70708, 2)])

/-- Fully split scalar CSR row 145438, above 894139. -/
theorem row_145438 : ordinaryPi (FullData.A.row (145438 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 894139) := ⟨Elkies28.K28Z023.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145438 : Fin 149155) 894139
    Elkies28.K28Z023.datum298.translatedRoot Elkies28.K28Z023.datum299.translatedRoot Elkies28.K28Z023.datum300.translatedRoot
    Elkies28.K28Z023.datum298.exponent Elkies28.K28Z023.datum299.exponent Elkies28.K28Z023.datum300.exponent
    Elkies28.K28Z023.datum298.root Elkies28.K28Z023.datum299.root Elkies28.K28Z023.datum300.root
    70715 70716 70717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum298 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum298 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum298 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum299 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum299 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum299 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum300 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum300 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum300 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145438) =
      [(70715, 2), (70716, 2), (70717, 2)])

/-- Fully split scalar CSR row 145439, above 894193. -/
theorem row_145439 : ordinaryPi (FullData.A.row (145439 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 894193) := ⟨Elkies28.K28Z023.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145439 : Fin 149155) 894193
    Elkies28.K28Z023.datum305.translatedRoot Elkies28.K28Z023.datum306.translatedRoot Elkies28.K28Z023.datum307.translatedRoot
    Elkies28.K28Z023.datum305.exponent Elkies28.K28Z023.datum306.exponent Elkies28.K28Z023.datum307.exponent
    Elkies28.K28Z023.datum305.root Elkies28.K28Z023.datum306.root Elkies28.K28Z023.datum307.root
    70722 70723 70724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum305 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum305 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum305 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum306 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum306 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum306 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum307 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum307 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum307 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145439) =
      [(70722, 2), (70723, 2), (70724, 2)])

/-- Fully split scalar CSR row 145440, above 894343. -/
theorem row_145440 : ordinaryPi (FullData.A.row (145440 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 894343) := ⟨Elkies28.K28Z023.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145440 : Fin 149155) 894343
    Elkies28.K28Z023.datum317.translatedRoot Elkies28.K28Z023.datum318.translatedRoot Elkies28.K28Z023.datum319.translatedRoot
    Elkies28.K28Z023.datum317.exponent Elkies28.K28Z023.datum318.exponent Elkies28.K28Z023.datum319.exponent
    Elkies28.K28Z023.datum317.root Elkies28.K28Z023.datum318.root Elkies28.K28Z023.datum319.root
    70734 70735 70736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum317 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum317 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum317 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum318 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum318 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum318 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum319 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum319 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum319 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145440) =
      [(70734, 2), (70735, 2), (70736, 2)])

/-- Fully split scalar CSR row 145441, above 894409. -/
theorem row_145441 : ordinaryPi (FullData.A.row (145441 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 894409) := ⟨Elkies28.K28Z023.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145441 : Fin 149155) 894409
    Elkies28.K28Z023.datum322.translatedRoot Elkies28.K28Z023.datum323.translatedRoot Elkies28.K28Z023.datum324.translatedRoot
    Elkies28.K28Z023.datum322.exponent Elkies28.K28Z023.datum323.exponent Elkies28.K28Z023.datum324.exponent
    Elkies28.K28Z023.datum322.root Elkies28.K28Z023.datum323.root Elkies28.K28Z023.datum324.root
    70739 70740 70741
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum322 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum322 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum322 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum323 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum323 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum323 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum324 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum324 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum324 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70741, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145441) =
      [(70739, 2), (70740, 2), (70741, 2)])

/-- Fully split scalar CSR row 145442, above 894427. -/
theorem row_145442 : ordinaryPi (FullData.A.row (145442 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 894427) := ⟨Elkies28.K28Z023.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145442 : Fin 149155) 894427
    Elkies28.K28Z023.datum326.translatedRoot Elkies28.K28Z023.datum327.translatedRoot Elkies28.K28Z023.datum328.translatedRoot
    Elkies28.K28Z023.datum326.exponent Elkies28.K28Z023.datum327.exponent Elkies28.K28Z023.datum328.exponent
    Elkies28.K28Z023.datum326.root Elkies28.K28Z023.datum327.root Elkies28.K28Z023.datum328.root
    70743 70744 70745
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum326 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum326 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum326 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum327 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum327 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum327 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum328 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum328 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum328 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70745, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145442) =
      [(70743, 2), (70744, 2), (70745, 2)])

/-- Fully split scalar CSR row 145443, above 894547. -/
theorem row_145443 : ordinaryPi (FullData.A.row (145443 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 894547) := ⟨Elkies28.K28Z023.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145443 : Fin 149155) 894547
    Elkies28.K28Z023.datum335.translatedRoot Elkies28.K28Z023.datum336.translatedRoot Elkies28.K28Z023.datum337.translatedRoot
    Elkies28.K28Z023.datum335.exponent Elkies28.K28Z023.datum336.exponent Elkies28.K28Z023.datum337.exponent
    Elkies28.K28Z023.datum335.root Elkies28.K28Z023.datum336.root Elkies28.K28Z023.datum337.root
    70752 70753 70754
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum335 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum335 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum335 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum336 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum336 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum336 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum337 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum337 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum337 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70754, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145443) =
      [(70752, 2), (70753, 2), (70754, 2)])

/-- Fully split scalar CSR row 145444, above 894589. -/
theorem row_145444 : ordinaryPi (FullData.A.row (145444 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 894589) := ⟨Elkies28.K28Z023.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145444 : Fin 149155) 894589
    Elkies28.K28Z023.datum340.translatedRoot Elkies28.K28Z023.datum341.translatedRoot Elkies28.K28Z023.datum342.translatedRoot
    Elkies28.K28Z023.datum340.exponent Elkies28.K28Z023.datum341.exponent Elkies28.K28Z023.datum342.exponent
    Elkies28.K28Z023.datum340.root Elkies28.K28Z023.datum341.root Elkies28.K28Z023.datum342.root
    70757 70758 70759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum340 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum340 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum340 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum341 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum341 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum341 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum342 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum342 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum342 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145444) =
      [(70757, 2), (70758, 2), (70759, 2)])

/-- Fully split scalar CSR row 145445, above 894611. -/
theorem row_145445 : ordinaryPi (FullData.A.row (145445 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 894611) := ⟨Elkies28.K28Z023.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145445 : Fin 149155) 894611
    Elkies28.K28Z023.datum343.translatedRoot Elkies28.K28Z023.datum344.translatedRoot Elkies28.K28Z023.datum345.translatedRoot
    Elkies28.K28Z023.datum343.exponent Elkies28.K28Z023.datum344.exponent Elkies28.K28Z023.datum345.exponent
    Elkies28.K28Z023.datum343.root Elkies28.K28Z023.datum344.root Elkies28.K28Z023.datum345.root
    70760 70761 70762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum343 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum343 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum343 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum344 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum344 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum344 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum345 ∈ Elkies28.K28C353.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum345 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum345 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨70762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145445) =
      [(70760, 2), (70761, 2), (70762, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
