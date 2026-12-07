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
/-- Fully split scalar CSR row 145146, above 871231. -/
theorem row_145146 : ordinaryPi (FullData.A.row (145146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871231) := ⟨Elkies28.K28Z021.datum602.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145146 : Fin 149155) 871231
    Elkies28.K28Z021.datum602.translatedRoot Elkies28.K28Z021.datum603.translatedRoot Elkies28.K28Z021.datum604.translatedRoot
    Elkies28.K28Z021.datum602.exponent Elkies28.K28Z021.datum603.exponent Elkies28.K28Z021.datum604.exponent
    Elkies28.K28Z021.datum602.root Elkies28.K28Z021.datum603.root Elkies28.K28Z021.datum604.root
    69019 69020 69021
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum602 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum602 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum602 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum603 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum603 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum603 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum604 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum604 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum604 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69021, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145146) =
      [(69019, 2), (69020, 2), (69021, 2)])

/-- Fully split scalar CSR row 145147, above 871259. -/
theorem row_145147 : ordinaryPi (FullData.A.row (145147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871259) := ⟨Elkies28.K28Z021.datum605.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145147 : Fin 149155) 871259
    Elkies28.K28Z021.datum605.translatedRoot Elkies28.K28Z021.datum606.translatedRoot Elkies28.K28Z021.datum607.translatedRoot
    Elkies28.K28Z021.datum605.exponent Elkies28.K28Z021.datum606.exponent Elkies28.K28Z021.datum607.exponent
    Elkies28.K28Z021.datum605.root Elkies28.K28Z021.datum606.root Elkies28.K28Z021.datum607.root
    69022 69023 69024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum605 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum605 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum605 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum606 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum606 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum606 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum607 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum607 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum607 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145147) =
      [(69022, 2), (69023, 2), (69024, 2)])

/-- Fully split scalar CSR row 145148, above 871349. -/
theorem row_145148 : ordinaryPi (FullData.A.row (145148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871349) := ⟨Elkies28.K28Z021.datum611.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145148 : Fin 149155) 871349
    Elkies28.K28Z021.datum611.translatedRoot Elkies28.K28Z021.datum612.translatedRoot Elkies28.K28Z021.datum613.translatedRoot
    Elkies28.K28Z021.datum611.exponent Elkies28.K28Z021.datum612.exponent Elkies28.K28Z021.datum613.exponent
    Elkies28.K28Z021.datum611.root Elkies28.K28Z021.datum612.root Elkies28.K28Z021.datum613.root
    69028 69029 69030
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum611 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum611 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum611 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum612 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum612 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum612 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum613 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum613 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum613 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum613 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum613 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69030, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145148) =
      [(69028, 2), (69029, 2), (69030, 2)])

/-- Fully split scalar CSR row 145149, above 871463. -/
theorem row_145149 : ordinaryPi (FullData.A.row (145149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871463) := ⟨Elkies28.K28Z021.datum617.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145149 : Fin 149155) 871463
    Elkies28.K28Z021.datum617.translatedRoot Elkies28.K28Z021.datum618.translatedRoot Elkies28.K28Z021.datum619.translatedRoot
    Elkies28.K28Z021.datum617.exponent Elkies28.K28Z021.datum618.exponent Elkies28.K28Z021.datum619.exponent
    Elkies28.K28Z021.datum617.root Elkies28.K28Z021.datum618.root Elkies28.K28Z021.datum619.root
    69034 69035 69036
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum617 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum617 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum617 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum618 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum618 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum618 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum619 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum619 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum619 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69036, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145149) =
      [(69034, 2), (69035, 2), (69036, 2)])

/-- Fully split scalar CSR row 145150, above 871517. -/
theorem row_145150 : ordinaryPi (FullData.A.row (145150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871517) := ⟨Elkies28.K28Z021.datum622.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145150 : Fin 149155) 871517
    Elkies28.K28Z021.datum622.translatedRoot Elkies28.K28Z021.datum623.translatedRoot Elkies28.K28Z021.datum624.translatedRoot
    Elkies28.K28Z021.datum622.exponent Elkies28.K28Z021.datum623.exponent Elkies28.K28Z021.datum624.exponent
    Elkies28.K28Z021.datum622.root Elkies28.K28Z021.datum623.root Elkies28.K28Z021.datum624.root
    69039 69040 69041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum622 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum622 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum622 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum623 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum623 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum623 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum624 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum624 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum624 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145150) =
      [(69039, 2), (69040, 2), (69041, 2)])

/-- Fully split scalar CSR row 145151, above 871531. -/
theorem row_145151 : ordinaryPi (FullData.A.row (145151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871531) := ⟨Elkies28.K28Z021.datum625.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145151 : Fin 149155) 871531
    Elkies28.K28Z021.datum625.translatedRoot Elkies28.K28Z021.datum626.translatedRoot Elkies28.K28Z021.datum627.translatedRoot
    Elkies28.K28Z021.datum625.exponent Elkies28.K28Z021.datum626.exponent Elkies28.K28Z021.datum627.exponent
    Elkies28.K28Z021.datum625.root Elkies28.K28Z021.datum626.root Elkies28.K28Z021.datum627.root
    69042 69043 69044
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum625 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum625 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum625 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum626 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum626 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum626 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum627 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum627 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum627 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69044, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145151) =
      [(69042, 2), (69043, 2), (69044, 2)])

/-- Fully split scalar CSR row 145152, above 871649. -/
theorem row_145152 : ordinaryPi (FullData.A.row (145152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871649) := ⟨Elkies28.K28Z021.datum632.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145152 : Fin 149155) 871649
    Elkies28.K28Z021.datum632.translatedRoot Elkies28.K28Z021.datum633.translatedRoot Elkies28.K28Z021.datum634.translatedRoot
    Elkies28.K28Z021.datum632.exponent Elkies28.K28Z021.datum633.exponent Elkies28.K28Z021.datum634.exponent
    Elkies28.K28Z021.datum632.root Elkies28.K28Z021.datum633.root Elkies28.K28Z021.datum634.root
    69049 69050 69051
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum632 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum632 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum632 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum633 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum633 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum633 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum634 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum634 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum634 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69051, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145152) =
      [(69049, 2), (69050, 2), (69051, 2)])

/-- Fully split scalar CSR row 145153, above 871687. -/
theorem row_145153 : ordinaryPi (FullData.A.row (145153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871687) := ⟨Elkies28.K28Z021.datum638.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145153 : Fin 149155) 871687
    Elkies28.K28Z021.datum638.translatedRoot Elkies28.K28Z021.datum639.translatedRoot Elkies28.K28Z021.datum640.translatedRoot
    Elkies28.K28Z021.datum638.exponent Elkies28.K28Z021.datum639.exponent Elkies28.K28Z021.datum640.exponent
    Elkies28.K28Z021.datum638.root Elkies28.K28Z021.datum639.root Elkies28.K28Z021.datum640.root
    69055 69056 69057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum638 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum638 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum638 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum639 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum639 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum639 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum640 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum640 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum640 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145153) =
      [(69055, 2), (69056, 2), (69057, 2)])

/-- Fully split scalar CSR row 145154, above 871763. -/
theorem row_145154 : ordinaryPi (FullData.A.row (145154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871763) := ⟨Elkies28.K28Z021.datum641.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145154 : Fin 149155) 871763
    Elkies28.K28Z021.datum641.translatedRoot Elkies28.K28Z021.datum642.translatedRoot Elkies28.K28Z021.datum643.translatedRoot
    Elkies28.K28Z021.datum641.exponent Elkies28.K28Z021.datum642.exponent Elkies28.K28Z021.datum643.exponent
    Elkies28.K28Z021.datum641.root Elkies28.K28Z021.datum642.root Elkies28.K28Z021.datum643.root
    69058 69059 69060
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum641 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum641 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum641 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum642 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum642 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum642 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum643 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum643 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum643 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69060, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145154) =
      [(69058, 2), (69059, 2), (69060, 2)])

/-- Fully split scalar CSR row 145155, above 871817. -/
theorem row_145155 : ordinaryPi (FullData.A.row (145155 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871817) := ⟨Elkies28.K28Z021.datum646.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145155 : Fin 149155) 871817
    Elkies28.K28Z021.datum646.translatedRoot Elkies28.K28Z021.datum647.translatedRoot Elkies28.K28Z021.datum648.translatedRoot
    Elkies28.K28Z021.datum646.exponent Elkies28.K28Z021.datum647.exponent Elkies28.K28Z021.datum648.exponent
    Elkies28.K28Z021.datum646.root Elkies28.K28Z021.datum647.root Elkies28.K28Z021.datum648.root
    69063 69064 69065
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum646 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum646 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum646 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum647 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum647 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum647 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum648 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum648 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum648 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69065, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145155) =
      [(69063, 2), (69064, 2), (69065, 2)])

/-- Fully split scalar CSR row 145156, above 871883. -/
theorem row_145156 : ordinaryPi (FullData.A.row (145156 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871883) := ⟨Elkies28.K28Z021.datum651.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145156 : Fin 149155) 871883
    Elkies28.K28Z021.datum651.translatedRoot Elkies28.K28Z021.datum652.translatedRoot Elkies28.K28Z021.datum653.translatedRoot
    Elkies28.K28Z021.datum651.exponent Elkies28.K28Z021.datum652.exponent Elkies28.K28Z021.datum653.exponent
    Elkies28.K28Z021.datum651.root Elkies28.K28Z021.datum652.root Elkies28.K28Z021.datum653.root
    69068 69069 69070
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum651 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum651 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum651 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum652 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum652 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum652 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum653 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum653 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum653 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69070, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145156) =
      [(69068, 2), (69069, 2), (69070, 2)])

/-- Fully split scalar CSR row 145157, above 871931. -/
theorem row_145157 : ordinaryPi (FullData.A.row (145157 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871931) := ⟨Elkies28.K28Z021.datum655.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145157 : Fin 149155) 871931
    Elkies28.K28Z021.datum655.translatedRoot Elkies28.K28Z021.datum656.translatedRoot Elkies28.K28Z021.datum657.translatedRoot
    Elkies28.K28Z021.datum655.exponent Elkies28.K28Z021.datum656.exponent Elkies28.K28Z021.datum657.exponent
    Elkies28.K28Z021.datum655.root Elkies28.K28Z021.datum656.root Elkies28.K28Z021.datum657.root
    69072 69073 69074
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum655 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum655 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum655 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum656 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum656 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum656 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum657 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum657 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum657 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69074, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145157) =
      [(69072, 2), (69073, 2), (69074, 2)])

/-- Fully split scalar CSR row 145158, above 871957. -/
theorem row_145158 : ordinaryPi (FullData.A.row (145158 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871957) := ⟨Elkies28.K28Z021.datum658.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145158 : Fin 149155) 871957
    Elkies28.K28Z021.datum658.translatedRoot Elkies28.K28Z021.datum659.translatedRoot Elkies28.K28Z021.datum660.translatedRoot
    Elkies28.K28Z021.datum658.exponent Elkies28.K28Z021.datum659.exponent Elkies28.K28Z021.datum660.exponent
    Elkies28.K28Z021.datum658.root Elkies28.K28Z021.datum659.root Elkies28.K28Z021.datum660.root
    69075 69076 69077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum658 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum658 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum658 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum659 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum659 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum659 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum660 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum660 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum660 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145158) =
      [(69075, 2), (69076, 2), (69077, 2)])

/-- Fully split scalar CSR row 145159, above 871973. -/
theorem row_145159 : ordinaryPi (FullData.A.row (145159 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871973) := ⟨Elkies28.K28Z021.datum662.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145159 : Fin 149155) 871973
    Elkies28.K28Z021.datum662.translatedRoot Elkies28.K28Z021.datum663.translatedRoot Elkies28.K28Z021.datum664.translatedRoot
    Elkies28.K28Z021.datum662.exponent Elkies28.K28Z021.datum663.exponent Elkies28.K28Z021.datum664.exponent
    Elkies28.K28Z021.datum662.root Elkies28.K28Z021.datum663.root Elkies28.K28Z021.datum664.root
    69079 69080 69081
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum662 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum662 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum662 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum663 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum663 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum663 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum664 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum664 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum664 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69081, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145159) =
      [(69079, 2), (69080, 2), (69081, 2)])

/-- Fully split scalar CSR row 145160, above 871993. -/
theorem row_145160 : ordinaryPi (FullData.A.row (145160 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871993) := ⟨Elkies28.K28Z021.datum665.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145160 : Fin 149155) 871993
    Elkies28.K28Z021.datum665.translatedRoot Elkies28.K28Z021.datum666.translatedRoot Elkies28.K28Z021.datum667.translatedRoot
    Elkies28.K28Z021.datum665.exponent Elkies28.K28Z021.datum666.exponent Elkies28.K28Z021.datum667.exponent
    Elkies28.K28Z021.datum665.root Elkies28.K28Z021.datum666.root Elkies28.K28Z021.datum667.root
    69082 69083 69084
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum665 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum665 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum665 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum666 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum666 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum666 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum667 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum667 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum667 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69084, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145160) =
      [(69082, 2), (69083, 2), (69084, 2)])

/-- Fully split scalar CSR row 145161, above 872017. -/
theorem row_145161 : ordinaryPi (FullData.A.row (145161 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 872017) := ⟨Elkies28.K28Z021.datum668.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145161 : Fin 149155) 872017
    Elkies28.K28Z021.datum668.translatedRoot Elkies28.K28Z021.datum669.translatedRoot Elkies28.K28Z021.datum670.translatedRoot
    Elkies28.K28Z021.datum668.exponent Elkies28.K28Z021.datum669.exponent Elkies28.K28Z021.datum670.exponent
    Elkies28.K28Z021.datum668.root Elkies28.K28Z021.datum669.root Elkies28.K28Z021.datum670.root
    69085 69086 69087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum668 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum668 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum668 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum669 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum669 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum669 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum670 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum670 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum670 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145161) =
      [(69085, 2), (69086, 2), (69087, 2)])

/-- Fully split scalar CSR row 145162, above 872077. -/
theorem row_145162 : ordinaryPi (FullData.A.row (145162 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 872077) := ⟨Elkies28.K28Z021.datum675.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145162 : Fin 149155) 872077
    Elkies28.K28Z021.datum675.translatedRoot Elkies28.K28Z021.datum676.translatedRoot Elkies28.K28Z021.datum677.translatedRoot
    Elkies28.K28Z021.datum675.exponent Elkies28.K28Z021.datum676.exponent Elkies28.K28Z021.datum677.exponent
    Elkies28.K28Z021.datum675.root Elkies28.K28Z021.datum676.root Elkies28.K28Z021.datum677.root
    69092 69093 69094
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum675 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum675 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum675 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum676 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum676 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum676 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum677 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum677 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum677 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69094, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145162) =
      [(69092, 2), (69093, 2), (69094, 2)])

/-- Fully split scalar CSR row 145163, above 872177. -/
theorem row_145163 : ordinaryPi (FullData.A.row (145163 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 872177) := ⟨Elkies28.K28Z021.datum685.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145163 : Fin 149155) 872177
    Elkies28.K28Z021.datum685.translatedRoot Elkies28.K28Z021.datum686.translatedRoot Elkies28.K28Z021.datum687.translatedRoot
    Elkies28.K28Z021.datum685.exponent Elkies28.K28Z021.datum686.exponent Elkies28.K28Z021.datum687.exponent
    Elkies28.K28Z021.datum685.root Elkies28.K28Z021.datum686.root Elkies28.K28Z021.datum687.root
    69102 69103 69104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum685 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum685 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum685 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum686 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum686 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum686 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum687 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum687 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum687 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145163) =
      [(69102, 2), (69103, 2), (69104, 2)])

/-- Fully split scalar CSR row 145164, above 872203. -/
theorem row_145164 : ordinaryPi (FullData.A.row (145164 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 872203) := ⟨Elkies28.K28Z021.datum689.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145164 : Fin 149155) 872203
    Elkies28.K28Z021.datum689.translatedRoot Elkies28.K28Z021.datum690.translatedRoot Elkies28.K28Z021.datum691.translatedRoot
    Elkies28.K28Z021.datum689.exponent Elkies28.K28Z021.datum690.exponent Elkies28.K28Z021.datum691.exponent
    Elkies28.K28Z021.datum689.root Elkies28.K28Z021.datum690.root Elkies28.K28Z021.datum691.root
    69106 69107 69108
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum689 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum689 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum689 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum690 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum690 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum690 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum691 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum691 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum691 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69108, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145164) =
      [(69106, 2), (69107, 2), (69108, 2)])

/-- Fully split scalar CSR row 145165, above 872231. -/
theorem row_145165 : ordinaryPi (FullData.A.row (145165 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 872231) := ⟨Elkies28.K28Z021.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145165 : Fin 149155) 872231
    Elkies28.K28Z021.datum692.translatedRoot Elkies28.K28Z021.datum693.translatedRoot Elkies28.K28Z021.datum694.translatedRoot
    Elkies28.K28Z021.datum692.exponent Elkies28.K28Z021.datum693.exponent Elkies28.K28Z021.datum694.exponent
    Elkies28.K28Z021.datum692.root Elkies28.K28Z021.datum693.root Elkies28.K28Z021.datum694.root
    69109 69110 69111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum692 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum692 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum692 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum693 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum693 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum693 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum694 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum694 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum694 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145165) =
      [(69109, 2), (69110, 2), (69111, 2)])

/-- Fully split scalar CSR row 145166, above 872317. -/
theorem row_145166 : ordinaryPi (FullData.A.row (145166 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 872317) := ⟨Elkies28.K28Z021.datum701.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145166 : Fin 149155) 872317
    Elkies28.K28Z021.datum701.translatedRoot Elkies28.K28Z021.datum702.translatedRoot Elkies28.K28Z021.datum703.translatedRoot
    Elkies28.K28Z021.datum701.exponent Elkies28.K28Z021.datum702.exponent Elkies28.K28Z021.datum703.exponent
    Elkies28.K28Z021.datum701.root Elkies28.K28Z021.datum702.root Elkies28.K28Z021.datum703.root
    69118 69119 69120
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum701 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum701 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum701 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum702 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum702 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum702 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum703 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum703 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum703 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69120, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145166) =
      [(69118, 2), (69119, 2), (69120, 2)])

/-- Fully split scalar CSR row 145167, above 872369. -/
theorem row_145167 : ordinaryPi (FullData.A.row (145167 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 872369) := ⟨Elkies28.K28Z021.datum707.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145167 : Fin 149155) 872369
    Elkies28.K28Z021.datum707.translatedRoot Elkies28.K28Z021.datum708.translatedRoot Elkies28.K28Z021.datum709.translatedRoot
    Elkies28.K28Z021.datum707.exponent Elkies28.K28Z021.datum708.exponent Elkies28.K28Z021.datum709.exponent
    Elkies28.K28Z021.datum707.root Elkies28.K28Z021.datum708.root Elkies28.K28Z021.datum709.root
    69124 69125 69126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum707 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum707 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum707 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum708 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum708 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum708 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum709 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum709 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum709 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145167) =
      [(69124, 2), (69125, 2), (69126, 2)])

/-- Fully split scalar CSR row 145168, above 872561. -/
theorem row_145168 : ordinaryPi (FullData.A.row (145168 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 872561) := ⟨Elkies28.K28Z021.datum717.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145168 : Fin 149155) 872561
    Elkies28.K28Z021.datum717.translatedRoot Elkies28.K28Z021.datum718.translatedRoot Elkies28.K28Z021.datum719.translatedRoot
    Elkies28.K28Z021.datum717.exponent Elkies28.K28Z021.datum718.exponent Elkies28.K28Z021.datum719.exponent
    Elkies28.K28Z021.datum717.root Elkies28.K28Z021.datum718.root Elkies28.K28Z021.datum719.root
    69134 69135 69136
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum717 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum717 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum717 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum718 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum718 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum718 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum719 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum719 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum719 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69136, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145168) =
      [(69134, 2), (69135, 2), (69136, 2)])

/-- Fully split scalar CSR row 145169, above 872567. -/
theorem row_145169 : ordinaryPi (FullData.A.row (145169 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 872567) := ⟨Elkies28.K28Z021.datum720.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145169 : Fin 149155) 872567
    Elkies28.K28Z021.datum720.translatedRoot Elkies28.K28Z021.datum721.translatedRoot Elkies28.K28Z021.datum722.translatedRoot
    Elkies28.K28Z021.datum720.exponent Elkies28.K28Z021.datum721.exponent Elkies28.K28Z021.datum722.exponent
    Elkies28.K28Z021.datum720.root Elkies28.K28Z021.datum721.root Elkies28.K28Z021.datum722.root
    69137 69138 69139
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum720 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum720 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum720 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum721 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum721 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum721 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum722 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum722 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum722 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69139, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145169) =
      [(69137, 2), (69138, 2), (69139, 2)])

/-- Fully split scalar CSR row 145170, above 872731. -/
theorem row_145170 : ordinaryPi (FullData.A.row (145170 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 872731) := ⟨Elkies28.K28Z021.datum726.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145170 : Fin 149155) 872731
    Elkies28.K28Z021.datum726.translatedRoot Elkies28.K28Z021.datum727.translatedRoot Elkies28.K28Z021.datum728.translatedRoot
    Elkies28.K28Z021.datum726.exponent Elkies28.K28Z021.datum727.exponent Elkies28.K28Z021.datum728.exponent
    Elkies28.K28Z021.datum726.root Elkies28.K28Z021.datum727.root Elkies28.K28Z021.datum728.root
    69143 69144 69145
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum726 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum726 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum726 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum727 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum727 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum727 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum728 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum728 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum728 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69145, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145170) =
      [(69143, 2), (69144, 2), (69145, 2)])

/-- Fully split scalar CSR row 145171, above 872749. -/
theorem row_145171 : ordinaryPi (FullData.A.row (145171 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 872749) := ⟨Elkies28.K28Z021.datum730.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145171 : Fin 149155) 872749
    Elkies28.K28Z021.datum730.translatedRoot Elkies28.K28Z021.datum731.translatedRoot Elkies28.K28Z021.datum732.translatedRoot
    Elkies28.K28Z021.datum730.exponent Elkies28.K28Z021.datum731.exponent Elkies28.K28Z021.datum732.exponent
    Elkies28.K28Z021.datum730.root Elkies28.K28Z021.datum731.root Elkies28.K28Z021.datum732.root
    69147 69148 69149
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum730 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum730 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum730 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum731 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum731 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum731 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum732 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum732 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum732 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69149, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145171) =
      [(69147, 2), (69148, 2), (69149, 2)])

/-- Fully split scalar CSR row 145172, above 872863. -/
theorem row_145172 : ordinaryPi (FullData.A.row (145172 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 872863) := ⟨Elkies28.K28Z021.datum733.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145172 : Fin 149155) 872863
    Elkies28.K28Z021.datum733.translatedRoot Elkies28.K28Z021.datum734.translatedRoot Elkies28.K28Z021.datum735.translatedRoot
    Elkies28.K28Z021.datum733.exponent Elkies28.K28Z021.datum734.exponent Elkies28.K28Z021.datum735.exponent
    Elkies28.K28Z021.datum733.root Elkies28.K28Z021.datum734.root Elkies28.K28Z021.datum735.root
    69150 69151 69152
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum733 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum733 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum733 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum734 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum734 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum734 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum735 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum735 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum735 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69152, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145172) =
      [(69150, 2), (69151, 2), (69152, 2)])

/-- Fully split scalar CSR row 145173, above 872923. -/
theorem row_145173 : ordinaryPi (FullData.A.row (145173 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 872923) := ⟨Elkies28.K28Z021.datum736.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145173 : Fin 149155) 872923
    Elkies28.K28Z021.datum736.translatedRoot Elkies28.K28Z021.datum737.translatedRoot Elkies28.K28Z021.datum738.translatedRoot
    Elkies28.K28Z021.datum736.exponent Elkies28.K28Z021.datum737.exponent Elkies28.K28Z021.datum738.exponent
    Elkies28.K28Z021.datum736.root Elkies28.K28Z021.datum737.root Elkies28.K28Z021.datum738.root
    69153 69154 69155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum736 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum736 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum736 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum737 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum737 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum737 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum738 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum738 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum738 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145173) =
      [(69153, 2), (69154, 2), (69155, 2)])

/-- Fully split scalar CSR row 145174, above 873109. -/
theorem row_145174 : ordinaryPi (FullData.A.row (145174 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 873109) := ⟨Elkies28.K28Z021.datum746.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145174 : Fin 149155) 873109
    Elkies28.K28Z021.datum746.translatedRoot Elkies28.K28Z021.datum747.translatedRoot Elkies28.K28Z021.datum748.translatedRoot
    Elkies28.K28Z021.datum746.exponent Elkies28.K28Z021.datum747.exponent Elkies28.K28Z021.datum748.exponent
    Elkies28.K28Z021.datum746.root Elkies28.K28Z021.datum747.root Elkies28.K28Z021.datum748.root
    69163 69164 69165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum746 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum746 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum746 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum747 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum747 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum747 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum748 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum748 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum748 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145174) =
      [(69163, 2), (69164, 2), (69165, 2)])

/-- Fully split scalar CSR row 145175, above 873113. -/
theorem row_145175 : ordinaryPi (FullData.A.row (145175 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 873113) := ⟨Elkies28.K28Z021.datum749.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145175 : Fin 149155) 873113
    Elkies28.K28Z021.datum749.translatedRoot Elkies28.K28Z021.datum750.translatedRoot Elkies28.K28Z021.datum751.translatedRoot
    Elkies28.K28Z021.datum749.exponent Elkies28.K28Z021.datum750.exponent Elkies28.K28Z021.datum751.exponent
    Elkies28.K28Z021.datum749.root Elkies28.K28Z021.datum750.root Elkies28.K28Z021.datum751.root
    69166 69167 69168
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum749 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum749 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum749 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum750 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum750 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum750 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum751 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum751 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum751 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69168, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145175) =
      [(69166, 2), (69167, 2), (69168, 2)])

/-- Fully split scalar CSR row 145176, above 873121. -/
theorem row_145176 : ordinaryPi (FullData.A.row (145176 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 873121) := ⟨Elkies28.K28Z021.datum752.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145176 : Fin 149155) 873121
    Elkies28.K28Z021.datum752.translatedRoot Elkies28.K28Z021.datum753.translatedRoot Elkies28.K28Z021.datum754.translatedRoot
    Elkies28.K28Z021.datum752.exponent Elkies28.K28Z021.datum753.exponent Elkies28.K28Z021.datum754.exponent
    Elkies28.K28Z021.datum752.root Elkies28.K28Z021.datum753.root Elkies28.K28Z021.datum754.root
    69169 69170 69171
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum752 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum752 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum752 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum753 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum753 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum753 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum754 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum754 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum754 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69171, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145176) =
      [(69169, 2), (69170, 2), (69171, 2)])

/-- Fully split scalar CSR row 145177, above 873263. -/
theorem row_145177 : ordinaryPi (FullData.A.row (145177 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 873263) := ⟨Elkies28.K28Z021.datum759.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145177 : Fin 149155) 873263
    Elkies28.K28Z021.datum759.translatedRoot Elkies28.K28Z021.datum760.translatedRoot Elkies28.K28Z021.datum761.translatedRoot
    Elkies28.K28Z021.datum759.exponent Elkies28.K28Z021.datum760.exponent Elkies28.K28Z021.datum761.exponent
    Elkies28.K28Z021.datum759.root Elkies28.K28Z021.datum760.root Elkies28.K28Z021.datum761.root
    69176 69177 69178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum759 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum759 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum759 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum760 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum760 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum760 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum761 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum761 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum761 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145177) =
      [(69176, 2), (69177, 2), (69178, 2)])

/-- Fully split scalar CSR row 145178, above 873293. -/
theorem row_145178 : ordinaryPi (FullData.A.row (145178 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 873293) := ⟨Elkies28.K28Z021.datum762.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145178 : Fin 149155) 873293
    Elkies28.K28Z021.datum762.translatedRoot Elkies28.K28Z021.datum763.translatedRoot Elkies28.K28Z021.datum764.translatedRoot
    Elkies28.K28Z021.datum762.exponent Elkies28.K28Z021.datum763.exponent Elkies28.K28Z021.datum764.exponent
    Elkies28.K28Z021.datum762.root Elkies28.K28Z021.datum763.root Elkies28.K28Z021.datum764.root
    69179 69180 69181
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum762 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum762 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum762 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum763 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum763 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum763 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum764 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum764 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum764 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69181, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145178) =
      [(69179, 2), (69180, 2), (69181, 2)])

/-- Fully split scalar CSR row 145179, above 873571. -/
theorem row_145179 : ordinaryPi (FullData.A.row (145179 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 873571) := ⟨Elkies28.K28Z021.datum776.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145179 : Fin 149155) 873571
    Elkies28.K28Z021.datum776.translatedRoot Elkies28.K28Z021.datum777.translatedRoot Elkies28.K28Z021.datum778.translatedRoot
    Elkies28.K28Z021.datum776.exponent Elkies28.K28Z021.datum777.exponent Elkies28.K28Z021.datum778.exponent
    Elkies28.K28Z021.datum776.root Elkies28.K28Z021.datum777.root Elkies28.K28Z021.datum778.root
    69193 69194 69195
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum776 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum776 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum776 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum777 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum777 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum777 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum778 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum778 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum778 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69195, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145179) =
      [(69193, 2), (69194, 2), (69195, 2)])

/-- Fully split scalar CSR row 145180, above 873617. -/
theorem row_145180 : ordinaryPi (FullData.A.row (145180 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 873617) := ⟨Elkies28.K28Z021.datum779.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145180 : Fin 149155) 873617
    Elkies28.K28Z021.datum779.translatedRoot Elkies28.K28Z021.datum780.translatedRoot Elkies28.K28Z021.datum781.translatedRoot
    Elkies28.K28Z021.datum779.exponent Elkies28.K28Z021.datum780.exponent Elkies28.K28Z021.datum781.exponent
    Elkies28.K28Z021.datum779.root Elkies28.K28Z021.datum780.root Elkies28.K28Z021.datum781.root
    69196 69197 69198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum779 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum779 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum779 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum780 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum780 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum780 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum781 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum781 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum781 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145180) =
      [(69196, 2), (69197, 2), (69198, 2)])

/-- Fully split scalar CSR row 145181, above 873781. -/
theorem row_145181 : ordinaryPi (FullData.A.row (145181 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 873781) := ⟨Elkies28.K28Z021.datum792.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145181 : Fin 149155) 873781
    Elkies28.K28Z021.datum792.translatedRoot Elkies28.K28Z021.datum793.translatedRoot Elkies28.K28Z021.datum794.translatedRoot
    Elkies28.K28Z021.datum792.exponent Elkies28.K28Z021.datum793.exponent Elkies28.K28Z021.datum794.exponent
    Elkies28.K28Z021.datum792.root Elkies28.K28Z021.datum793.root Elkies28.K28Z021.datum794.root
    69209 69210 69211
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum792 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum792 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum792 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum793 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum793 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum793 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum794 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum794 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum794 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69211, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145181) =
      [(69209, 2), (69210, 2), (69211, 2)])

/-- Fully split scalar CSR row 145182, above 873877. -/
theorem row_145182 : ordinaryPi (FullData.A.row (145182 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 873877) := ⟨Elkies28.K28Z021.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145182 : Fin 149155) 873877
    Elkies28.K28Z021.datum796.translatedRoot Elkies28.K28Z021.datum797.translatedRoot Elkies28.K28Z021.datum798.translatedRoot
    Elkies28.K28Z021.datum796.exponent Elkies28.K28Z021.datum797.exponent Elkies28.K28Z021.datum798.exponent
    Elkies28.K28Z021.datum796.root Elkies28.K28Z021.datum797.root Elkies28.K28Z021.datum798.root
    69213 69214 69215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum796 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum796 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum796 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum797 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum797 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum797 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum798 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum798 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum798 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145182) =
      [(69213, 2), (69214, 2), (69215, 2)])

/-- Fully split scalar CSR row 145183, above 873989. -/
theorem row_145183 : ordinaryPi (FullData.A.row (145183 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 873989) := ⟨Elkies28.K28Z021.datum801.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145183 : Fin 149155) 873989
    Elkies28.K28Z021.datum801.translatedRoot Elkies28.K28Z021.datum802.translatedRoot Elkies28.K28Z021.datum803.translatedRoot
    Elkies28.K28Z021.datum801.exponent Elkies28.K28Z021.datum802.exponent Elkies28.K28Z021.datum803.exponent
    Elkies28.K28Z021.datum801.root Elkies28.K28Z021.datum802.root Elkies28.K28Z021.datum803.root
    69218 69219 69220
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum801 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum801 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum801 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum802 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum802 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum802 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum803 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum803 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum803 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69220, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145183) =
      [(69218, 2), (69219, 2), (69220, 2)])

/-- Fully split scalar CSR row 145184, above 874099. -/
theorem row_145184 : ordinaryPi (FullData.A.row (145184 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 874099) := ⟨Elkies28.K28Z021.datum807.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145184 : Fin 149155) 874099
    Elkies28.K28Z021.datum807.translatedRoot Elkies28.K28Z021.datum808.translatedRoot Elkies28.K28Z021.datum809.translatedRoot
    Elkies28.K28Z021.datum807.exponent Elkies28.K28Z021.datum808.exponent Elkies28.K28Z021.datum809.exponent
    Elkies28.K28Z021.datum807.root Elkies28.K28Z021.datum808.root Elkies28.K28Z021.datum809.root
    69224 69225 69226
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum807 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum807 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum807 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum808 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum808 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum808 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum809 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum809 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum809 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69226, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145184) =
      [(69224, 2), (69225, 2), (69226, 2)])

/-- Fully split scalar CSR row 145185, above 874109. -/
theorem row_145185 : ordinaryPi (FullData.A.row (145185 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 874109) := ⟨Elkies28.K28Z021.datum811.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145185 : Fin 149155) 874109
    Elkies28.K28Z021.datum811.translatedRoot Elkies28.K28Z021.datum812.translatedRoot Elkies28.K28Z021.datum813.translatedRoot
    Elkies28.K28Z021.datum811.exponent Elkies28.K28Z021.datum812.exponent Elkies28.K28Z021.datum813.exponent
    Elkies28.K28Z021.datum811.root Elkies28.K28Z021.datum812.root Elkies28.K28Z021.datum813.root
    69228 69229 69230
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum811 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum811 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum811 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum812 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum812 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum812 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum813 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum813 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum813 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69230, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145185) =
      [(69228, 2), (69229, 2), (69230, 2)])

/-- Fully split scalar CSR row 145186, above 874271. -/
theorem row_145186 : ordinaryPi (FullData.A.row (145186 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 874271) := ⟨Elkies28.K28Z021.datum822.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145186 : Fin 149155) 874271
    Elkies28.K28Z021.datum822.translatedRoot Elkies28.K28Z021.datum823.translatedRoot Elkies28.K28Z021.datum824.translatedRoot
    Elkies28.K28Z021.datum822.exponent Elkies28.K28Z021.datum823.exponent Elkies28.K28Z021.datum824.exponent
    Elkies28.K28Z021.datum822.root Elkies28.K28Z021.datum823.root Elkies28.K28Z021.datum824.root
    69239 69240 69241
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum822 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum822 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum822 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum823 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum823 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum823 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum824 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum824 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum824 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69241, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145186) =
      [(69239, 2), (69240, 2), (69241, 2)])

/-- Fully split scalar CSR row 145187, above 874277. -/
theorem row_145187 : ordinaryPi (FullData.A.row (145187 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 874277) := ⟨Elkies28.K28Z021.datum825.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145187 : Fin 149155) 874277
    Elkies28.K28Z021.datum825.translatedRoot Elkies28.K28Z021.datum826.translatedRoot Elkies28.K28Z021.datum827.translatedRoot
    Elkies28.K28Z021.datum825.exponent Elkies28.K28Z021.datum826.exponent Elkies28.K28Z021.datum827.exponent
    Elkies28.K28Z021.datum825.root Elkies28.K28Z021.datum826.root Elkies28.K28Z021.datum827.root
    69242 69243 69244
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum825 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum825 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum825 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum826 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum826 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum826 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum827 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum827 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum827 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69244, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145187) =
      [(69242, 2), (69243, 2), (69244, 2)])

/-- Fully split scalar CSR row 145188, above 874301. -/
theorem row_145188 : ordinaryPi (FullData.A.row (145188 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 874301) := ⟨Elkies28.K28Z021.datum828.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145188 : Fin 149155) 874301
    Elkies28.K28Z021.datum828.translatedRoot Elkies28.K28Z021.datum829.translatedRoot Elkies28.K28Z021.datum830.translatedRoot
    Elkies28.K28Z021.datum828.exponent Elkies28.K28Z021.datum829.exponent Elkies28.K28Z021.datum830.exponent
    Elkies28.K28Z021.datum828.root Elkies28.K28Z021.datum829.root Elkies28.K28Z021.datum830.root
    69245 69246 69247
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum828 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum828 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum828 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum829 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum829 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum829 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum830 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum830 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum830 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69247, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145188) =
      [(69245, 2), (69246, 2), (69247, 2)])

/-- Fully split scalar CSR row 145189, above 874303. -/
theorem row_145189 : ordinaryPi (FullData.A.row (145189 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 874303) := ⟨Elkies28.K28Z021.datum831.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145189 : Fin 149155) 874303
    Elkies28.K28Z021.datum831.translatedRoot Elkies28.K28Z021.datum832.translatedRoot Elkies28.K28Z021.datum833.translatedRoot
    Elkies28.K28Z021.datum831.exponent Elkies28.K28Z021.datum832.exponent Elkies28.K28Z021.datum833.exponent
    Elkies28.K28Z021.datum831.root Elkies28.K28Z021.datum832.root Elkies28.K28Z021.datum833.root
    69248 69249 69250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum831 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum831 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum831 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum832 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum832 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum832 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum833 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum833 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum833 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145189) =
      [(69248, 2), (69249, 2), (69250, 2)])

/-- Fully split scalar CSR row 145190, above 874597. -/
theorem row_145190 : ordinaryPi (FullData.A.row (145190 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 874597) := ⟨Elkies28.K28Z021.datum845.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145190 : Fin 149155) 874597
    Elkies28.K28Z021.datum845.translatedRoot Elkies28.K28Z021.datum846.translatedRoot Elkies28.K28Z021.datum847.translatedRoot
    Elkies28.K28Z021.datum845.exponent Elkies28.K28Z021.datum846.exponent Elkies28.K28Z021.datum847.exponent
    Elkies28.K28Z021.datum845.root Elkies28.K28Z021.datum846.root Elkies28.K28Z021.datum847.root
    69262 69263 69264
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum845 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum845 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum845 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum846 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum846 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum846 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum847 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum847 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum847 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69264, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145190) =
      [(69262, 2), (69263, 2), (69264, 2)])

/-- Fully split scalar CSR row 145191, above 874739. -/
theorem row_145191 : ordinaryPi (FullData.A.row (145191 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 874739) := ⟨Elkies28.K28Z021.datum854.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145191 : Fin 149155) 874739
    Elkies28.K28Z021.datum854.translatedRoot Elkies28.K28Z021.datum855.translatedRoot Elkies28.K28Z021.datum856.translatedRoot
    Elkies28.K28Z021.datum854.exponent Elkies28.K28Z021.datum855.exponent Elkies28.K28Z021.datum856.exponent
    Elkies28.K28Z021.datum854.root Elkies28.K28Z021.datum855.root Elkies28.K28Z021.datum856.root
    69271 69272 69273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum854 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum854 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum854 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum855 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum855 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum855 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum856 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum856 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum856 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145191) =
      [(69271, 2), (69272, 2), (69273, 2)])

/-- Fully split scalar CSR row 145192, above 874771. -/
theorem row_145192 : ordinaryPi (FullData.A.row (145192 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 874771) := ⟨Elkies28.K28Z021.datum858.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145192 : Fin 149155) 874771
    Elkies28.K28Z021.datum858.translatedRoot Elkies28.K28Z021.datum859.translatedRoot Elkies28.K28Z021.datum860.translatedRoot
    Elkies28.K28Z021.datum858.exponent Elkies28.K28Z021.datum859.exponent Elkies28.K28Z021.datum860.exponent
    Elkies28.K28Z021.datum858.root Elkies28.K28Z021.datum859.root Elkies28.K28Z021.datum860.root
    69275 69276 69277
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum858 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum858 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum858 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum859 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum859 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum859 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum860 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum860 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum860 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69277, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145192) =
      [(69275, 2), (69276, 2), (69277, 2)])

/-- Fully split scalar CSR row 145193, above 874799. -/
theorem row_145193 : ordinaryPi (FullData.A.row (145193 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 874799) := ⟨Elkies28.K28Z021.datum861.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145193 : Fin 149155) 874799
    Elkies28.K28Z021.datum861.translatedRoot Elkies28.K28Z021.datum862.translatedRoot Elkies28.K28Z021.datum863.translatedRoot
    Elkies28.K28Z021.datum861.exponent Elkies28.K28Z021.datum862.exponent Elkies28.K28Z021.datum863.exponent
    Elkies28.K28Z021.datum861.root Elkies28.K28Z021.datum862.root Elkies28.K28Z021.datum863.root
    69278 69279 69280
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum861 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum861 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum861 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum862 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum862 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum862 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum863 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum863 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum863 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69280, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145193) =
      [(69278, 2), (69279, 2), (69280, 2)])

/-- Fully split scalar CSR row 145194, above 874891. -/
theorem row_145194 : ordinaryPi (FullData.A.row (145194 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 874891) := ⟨Elkies28.K28Z021.datum869.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145194 : Fin 149155) 874891
    Elkies28.K28Z021.datum869.translatedRoot Elkies28.K28Z021.datum870.translatedRoot Elkies28.K28Z021.datum871.translatedRoot
    Elkies28.K28Z021.datum869.exponent Elkies28.K28Z021.datum870.exponent Elkies28.K28Z021.datum871.exponent
    Elkies28.K28Z021.datum869.root Elkies28.K28Z021.datum870.root Elkies28.K28Z021.datum871.root
    69286 69287 69288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum869 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum869 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum869 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum870 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum870 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum870 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum871 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum871 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum871 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145194) =
      [(69286, 2), (69287, 2), (69288, 2)])

/-- Fully split scalar CSR row 145195, above 874957. -/
theorem row_145195 : ordinaryPi (FullData.A.row (145195 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 874957) := ⟨Elkies28.K28Z021.datum872.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145195 : Fin 149155) 874957
    Elkies28.K28Z021.datum872.translatedRoot Elkies28.K28Z021.datum873.translatedRoot Elkies28.K28Z021.datum874.translatedRoot
    Elkies28.K28Z021.datum872.exponent Elkies28.K28Z021.datum873.exponent Elkies28.K28Z021.datum874.exponent
    Elkies28.K28Z021.datum872.root Elkies28.K28Z021.datum873.root Elkies28.K28Z021.datum874.root
    69289 69290 69291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum872 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum872 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum872 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum873 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum873 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum873 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum874 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum874 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum874 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145195) =
      [(69289, 2), (69290, 2), (69291, 2)])

/-- Fully split scalar CSR row 145196, above 875107. -/
theorem row_145196 : ordinaryPi (FullData.A.row (145196 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 875107) := ⟨Elkies28.K28Z021.datum876.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145196 : Fin 149155) 875107
    Elkies28.K28Z021.datum876.translatedRoot Elkies28.K28Z021.datum877.translatedRoot Elkies28.K28Z021.datum878.translatedRoot
    Elkies28.K28Z021.datum876.exponent Elkies28.K28Z021.datum877.exponent Elkies28.K28Z021.datum878.exponent
    Elkies28.K28Z021.datum876.root Elkies28.K28Z021.datum877.root Elkies28.K28Z021.datum878.root
    69293 69294 69295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum876 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum876 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum876 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum877 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum877 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum877 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum878 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum878 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum878 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145196) =
      [(69293, 2), (69294, 2), (69295, 2)])

/-- Fully split scalar CSR row 145197, above 875233. -/
theorem row_145197 : ordinaryPi (FullData.A.row (145197 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 875233) := ⟨Elkies28.K28Z021.datum885.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145197 : Fin 149155) 875233
    Elkies28.K28Z021.datum885.translatedRoot Elkies28.K28Z021.datum886.translatedRoot Elkies28.K28Z021.datum887.translatedRoot
    Elkies28.K28Z021.datum885.exponent Elkies28.K28Z021.datum886.exponent Elkies28.K28Z021.datum887.exponent
    Elkies28.K28Z021.datum885.root Elkies28.K28Z021.datum886.root Elkies28.K28Z021.datum887.root
    69302 69303 69304
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum885 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum885 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum885 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum886 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum886 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum886 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum887 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum887 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum887 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69304, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145197) =
      [(69302, 2), (69303, 2), (69304, 2)])

/-- Fully split scalar CSR row 145198, above 875261. -/
theorem row_145198 : ordinaryPi (FullData.A.row (145198 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 875261) := ⟨Elkies28.K28Z021.datum890.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145198 : Fin 149155) 875261
    Elkies28.K28Z021.datum890.translatedRoot Elkies28.K28Z021.datum891.translatedRoot Elkies28.K28Z021.datum892.translatedRoot
    Elkies28.K28Z021.datum890.exponent Elkies28.K28Z021.datum891.exponent Elkies28.K28Z021.datum892.exponent
    Elkies28.K28Z021.datum890.root Elkies28.K28Z021.datum891.root Elkies28.K28Z021.datum892.root
    69307 69308 69309
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum890 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum890 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum890 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum891 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum891 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum891 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum892 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum892 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum892 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69309, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145198) =
      [(69307, 2), (69308, 2), (69309, 2)])

/-- Fully split scalar CSR row 145199, above 875363. -/
theorem row_145199 : ordinaryPi (FullData.A.row (145199 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 875363) := ⟨Elkies28.K28Z021.datum897.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145199 : Fin 149155) 875363
    Elkies28.K28Z021.datum897.translatedRoot Elkies28.K28Z021.datum898.translatedRoot Elkies28.K28Z021.datum899.translatedRoot
    Elkies28.K28Z021.datum897.exponent Elkies28.K28Z021.datum898.exponent Elkies28.K28Z021.datum899.exponent
    Elkies28.K28Z021.datum897.root Elkies28.K28Z021.datum898.root Elkies28.K28Z021.datum899.root
    69314 69315 69316
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum897 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum897 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum897 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum898 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum898 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum898 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum899 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum899 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum899 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69316, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145199) =
      [(69314, 2), (69315, 2), (69316, 2)])

/-- Fully split scalar CSR row 145200, above 875443. -/
theorem row_145200 : ordinaryPi (FullData.A.row (145200 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 875443) := ⟨Elkies28.K28Z021.datum906.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145200 : Fin 149155) 875443
    Elkies28.K28Z021.datum906.translatedRoot Elkies28.K28Z021.datum907.translatedRoot Elkies28.K28Z021.datum908.translatedRoot
    Elkies28.K28Z021.datum906.exponent Elkies28.K28Z021.datum907.exponent Elkies28.K28Z021.datum908.exponent
    Elkies28.K28Z021.datum906.root Elkies28.K28Z021.datum907.root Elkies28.K28Z021.datum908.root
    69323 69324 69325
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum906 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum906 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum906 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum907 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum907 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum907 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum908 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum908 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum908 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69325, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145200) =
      [(69323, 2), (69324, 2), (69325, 2)])

/-- Fully split scalar CSR row 145201, above 875503. -/
theorem row_145201 : ordinaryPi (FullData.A.row (145201 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 875503) := ⟨Elkies28.K28Z021.datum911.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145201 : Fin 149155) 875503
    Elkies28.K28Z021.datum911.translatedRoot Elkies28.K28Z021.datum912.translatedRoot Elkies28.K28Z021.datum913.translatedRoot
    Elkies28.K28Z021.datum911.exponent Elkies28.K28Z021.datum912.exponent Elkies28.K28Z021.datum913.exponent
    Elkies28.K28Z021.datum911.root Elkies28.K28Z021.datum912.root Elkies28.K28Z021.datum913.root
    69328 69329 69330
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum911 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum911 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum911 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum912 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum912 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum912 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum913 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum913 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum913 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69330, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145201) =
      [(69328, 2), (69329, 2), (69330, 2)])

/-- Fully split scalar CSR row 145202, above 875543. -/
theorem row_145202 : ordinaryPi (FullData.A.row (145202 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 875543) := ⟨Elkies28.K28Z021.datum915.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145202 : Fin 149155) 875543
    Elkies28.K28Z021.datum915.translatedRoot Elkies28.K28Z021.datum916.translatedRoot Elkies28.K28Z021.datum917.translatedRoot
    Elkies28.K28Z021.datum915.exponent Elkies28.K28Z021.datum916.exponent Elkies28.K28Z021.datum917.exponent
    Elkies28.K28Z021.datum915.root Elkies28.K28Z021.datum916.root Elkies28.K28Z021.datum917.root
    69332 69333 69334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum915 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum915 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum915 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum916 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum916 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum916 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum917 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum917 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum917 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145202) =
      [(69332, 2), (69333, 2), (69334, 2)])

/-- Fully split scalar CSR row 145203, above 875621. -/
theorem row_145203 : ordinaryPi (FullData.A.row (145203 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 875621) := ⟨Elkies28.K28Z021.datum920.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145203 : Fin 149155) 875621
    Elkies28.K28Z021.datum920.translatedRoot Elkies28.K28Z021.datum921.translatedRoot Elkies28.K28Z021.datum922.translatedRoot
    Elkies28.K28Z021.datum920.exponent Elkies28.K28Z021.datum921.exponent Elkies28.K28Z021.datum922.exponent
    Elkies28.K28Z021.datum920.root Elkies28.K28Z021.datum921.root Elkies28.K28Z021.datum922.root
    69337 69338 69339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum920 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum920 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum920 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum921 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum921 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum921 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum922 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum922 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum922 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145203) =
      [(69337, 2), (69338, 2), (69339, 2)])

/-- Fully split scalar CSR row 145204, above 875629. -/
theorem row_145204 : ordinaryPi (FullData.A.row (145204 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 875629) := ⟨Elkies28.K28Z021.datum923.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145204 : Fin 149155) 875629
    Elkies28.K28Z021.datum923.translatedRoot Elkies28.K28Z021.datum924.translatedRoot Elkies28.K28Z021.datum925.translatedRoot
    Elkies28.K28Z021.datum923.exponent Elkies28.K28Z021.datum924.exponent Elkies28.K28Z021.datum925.exponent
    Elkies28.K28Z021.datum923.root Elkies28.K28Z021.datum924.root Elkies28.K28Z021.datum925.root
    69340 69341 69342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum923 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum923 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum923 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum924 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum924 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum924 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum925 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum925 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum925 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145204) =
      [(69340, 2), (69341, 2), (69342, 2)])

/-- Fully split scalar CSR row 145205, above 875681. -/
theorem row_145205 : ordinaryPi (FullData.A.row (145205 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 875681) := ⟨Elkies28.K28Z021.datum928.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145205 : Fin 149155) 875681
    Elkies28.K28Z021.datum928.translatedRoot Elkies28.K28Z021.datum929.translatedRoot Elkies28.K28Z021.datum930.translatedRoot
    Elkies28.K28Z021.datum928.exponent Elkies28.K28Z021.datum929.exponent Elkies28.K28Z021.datum930.exponent
    Elkies28.K28Z021.datum928.root Elkies28.K28Z021.datum929.root Elkies28.K28Z021.datum930.root
    69345 69346 69347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum928 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum928 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum928 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum929 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum929 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum929 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum930 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum930 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum930 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145205) =
      [(69345, 2), (69346, 2), (69347, 2)])

/-- Fully split scalar CSR row 145206, above 875851. -/
theorem row_145206 : ordinaryPi (FullData.A.row (145206 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 875851) := ⟨Elkies28.K28Z021.datum940.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145206 : Fin 149155) 875851
    Elkies28.K28Z021.datum940.translatedRoot Elkies28.K28Z021.datum941.translatedRoot Elkies28.K28Z021.datum942.translatedRoot
    Elkies28.K28Z021.datum940.exponent Elkies28.K28Z021.datum941.exponent Elkies28.K28Z021.datum942.exponent
    Elkies28.K28Z021.datum940.root Elkies28.K28Z021.datum941.root Elkies28.K28Z021.datum942.root
    69357 69358 69359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum940 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum940 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum940 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum941 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum941 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum941 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum942 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum942 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum942 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145206) =
      [(69357, 2), (69358, 2), (69359, 2)])

/-- Fully split scalar CSR row 145207, above 875929. -/
theorem row_145207 : ordinaryPi (FullData.A.row (145207 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 875929) := ⟨Elkies28.K28Z021.datum945.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145207 : Fin 149155) 875929
    Elkies28.K28Z021.datum945.translatedRoot Elkies28.K28Z021.datum946.translatedRoot Elkies28.K28Z021.datum947.translatedRoot
    Elkies28.K28Z021.datum945.exponent Elkies28.K28Z021.datum946.exponent Elkies28.K28Z021.datum947.exponent
    Elkies28.K28Z021.datum945.root Elkies28.K28Z021.datum946.root Elkies28.K28Z021.datum947.root
    69362 69363 69364
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum945 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum945 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum945 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum946 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum946 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum946 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum947 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum947 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum947 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69364, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145207) =
      [(69362, 2), (69363, 2), (69364, 2)])

/-- Fully split scalar CSR row 145208, above 875981. -/
theorem row_145208 : ordinaryPi (FullData.A.row (145208 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 875981) := ⟨Elkies28.K28Z021.datum951.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145208 : Fin 149155) 875981
    Elkies28.K28Z021.datum951.translatedRoot Elkies28.K28Z021.datum952.translatedRoot Elkies28.K28Z021.datum953.translatedRoot
    Elkies28.K28Z021.datum951.exponent Elkies28.K28Z021.datum952.exponent Elkies28.K28Z021.datum953.exponent
    Elkies28.K28Z021.datum951.root Elkies28.K28Z021.datum952.root Elkies28.K28Z021.datum953.root
    69368 69369 69370
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum951 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum951 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum951 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum952 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum952 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum952 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum953 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum953 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum953 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69370, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145208) =
      [(69368, 2), (69369, 2), (69370, 2)])

/-- Fully split scalar CSR row 145209, above 876077. -/
theorem row_145209 : ordinaryPi (FullData.A.row (145209 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 876077) := ⟨Elkies28.K28Z021.datum957.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145209 : Fin 149155) 876077
    Elkies28.K28Z021.datum957.translatedRoot Elkies28.K28Z021.datum958.translatedRoot Elkies28.K28Z021.datum959.translatedRoot
    Elkies28.K28Z021.datum957.exponent Elkies28.K28Z021.datum958.exponent Elkies28.K28Z021.datum959.exponent
    Elkies28.K28Z021.datum957.root Elkies28.K28Z021.datum958.root Elkies28.K28Z021.datum959.root
    69374 69375 69376
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum957 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum957 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum957 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum958 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum958 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum958 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum959 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum959 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum959 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69376, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145209) =
      [(69374, 2), (69375, 2), (69376, 2)])

/-- Fully split scalar CSR row 145210, above 876263. -/
theorem row_145210 : ordinaryPi (FullData.A.row (145210 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 876263) := ⟨Elkies28.K28Z021.datum969.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145210 : Fin 149155) 876263
    Elkies28.K28Z021.datum969.translatedRoot Elkies28.K28Z021.datum970.translatedRoot Elkies28.K28Z021.datum971.translatedRoot
    Elkies28.K28Z021.datum969.exponent Elkies28.K28Z021.datum970.exponent Elkies28.K28Z021.datum971.exponent
    Elkies28.K28Z021.datum969.root Elkies28.K28Z021.datum970.root Elkies28.K28Z021.datum971.root
    69386 69387 69388
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum969 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum969 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum969 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum970 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum970 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum970 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum971 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum971 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum971 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69388, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145210) =
      [(69386, 2), (69387, 2), (69388, 2)])

/-- Fully split scalar CSR row 145211, above 876287. -/
theorem row_145211 : ordinaryPi (FullData.A.row (145211 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 876287) := ⟨Elkies28.K28Z021.datum972.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145211 : Fin 149155) 876287
    Elkies28.K28Z021.datum972.translatedRoot Elkies28.K28Z021.datum973.translatedRoot Elkies28.K28Z021.datum974.translatedRoot
    Elkies28.K28Z021.datum972.exponent Elkies28.K28Z021.datum973.exponent Elkies28.K28Z021.datum974.exponent
    Elkies28.K28Z021.datum972.root Elkies28.K28Z021.datum973.root Elkies28.K28Z021.datum974.root
    69389 69390 69391
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum972 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum972 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum972 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum973 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum973 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum973 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum974 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum974 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum974 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69391, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145211) =
      [(69389, 2), (69390, 2), (69391, 2)])

/-- Fully split scalar CSR row 145212, above 876311. -/
theorem row_145212 : ordinaryPi (FullData.A.row (145212 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 876311) := ⟨Elkies28.K28Z021.datum977.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145212 : Fin 149155) 876311
    Elkies28.K28Z021.datum977.translatedRoot Elkies28.K28Z021.datum978.translatedRoot Elkies28.K28Z021.datum979.translatedRoot
    Elkies28.K28Z021.datum977.exponent Elkies28.K28Z021.datum978.exponent Elkies28.K28Z021.datum979.exponent
    Elkies28.K28Z021.datum977.root Elkies28.K28Z021.datum978.root Elkies28.K28Z021.datum979.root
    69394 69395 69396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum977 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum977 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum977 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum978 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum978 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum978 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum979 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum979 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum979 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145212) =
      [(69394, 2), (69395, 2), (69396, 2)])

/-- Fully split scalar CSR row 145213, above 876341. -/
theorem row_145213 : ordinaryPi (FullData.A.row (145213 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 876341) := ⟨Elkies28.K28Z021.datum981.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145213 : Fin 149155) 876341
    Elkies28.K28Z021.datum981.translatedRoot Elkies28.K28Z021.datum982.translatedRoot Elkies28.K28Z021.datum983.translatedRoot
    Elkies28.K28Z021.datum981.exponent Elkies28.K28Z021.datum982.exponent Elkies28.K28Z021.datum983.exponent
    Elkies28.K28Z021.datum981.root Elkies28.K28Z021.datum982.root Elkies28.K28Z021.datum983.root
    69398 69399 69400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum981 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum981 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum981 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum982 ∈ Elkies28.K28C346.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum982 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum982 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum983 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum983 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum983 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145213) =
      [(69398, 2), (69399, 2), (69400, 2)])

/-- Fully split scalar CSR row 145214, above 876433. -/
theorem row_145214 : ordinaryPi (FullData.A.row (145214 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 876433) := ⟨Elkies28.K28Z021.datum984.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145214 : Fin 149155) 876433
    Elkies28.K28Z021.datum984.translatedRoot Elkies28.K28Z021.datum985.translatedRoot Elkies28.K28Z021.datum986.translatedRoot
    Elkies28.K28Z021.datum984.exponent Elkies28.K28Z021.datum985.exponent Elkies28.K28Z021.datum986.exponent
    Elkies28.K28Z021.datum984.root Elkies28.K28Z021.datum985.root Elkies28.K28Z021.datum986.root
    69401 69402 69403
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum984 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum984 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum984 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum985 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum985 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum985 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum986 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum986 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum986 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69403, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145214) =
      [(69401, 2), (69402, 2), (69403, 2)])

/-- Fully split scalar CSR row 145215, above 876593. -/
theorem row_145215 : ordinaryPi (FullData.A.row (145215 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 876593) := ⟨Elkies28.K28Z021.datum994.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145215 : Fin 149155) 876593
    Elkies28.K28Z021.datum994.translatedRoot Elkies28.K28Z021.datum995.translatedRoot Elkies28.K28Z021.datum996.translatedRoot
    Elkies28.K28Z021.datum994.exponent Elkies28.K28Z021.datum995.exponent Elkies28.K28Z021.datum996.exponent
    Elkies28.K28Z021.datum994.root Elkies28.K28Z021.datum995.root Elkies28.K28Z021.datum996.root
    69411 69412 69413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum994 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum994 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum994 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum995 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum995 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum995 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum996 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum996 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum996 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145215) =
      [(69411, 2), (69412, 2), (69413, 2)])

/-- Fully split scalar CSR row 145216, above 876731. -/
theorem row_145216 : ordinaryPi (FullData.A.row (145216 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 876731) := ⟨Elkies28.K28Z022.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145216 : Fin 149155) 876731
    Elkies28.K28Z022.datum004.translatedRoot Elkies28.K28Z022.datum005.translatedRoot Elkies28.K28Z022.datum006.translatedRoot
    Elkies28.K28Z022.datum004.exponent Elkies28.K28Z022.datum005.exponent Elkies28.K28Z022.datum006.exponent
    Elkies28.K28Z022.datum004.root Elkies28.K28Z022.datum005.root Elkies28.K28Z022.datum006.root
    69421 69422 69423
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum004 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum004 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum004 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum005 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum005 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum005 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum006 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum006 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum006 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69423, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145216) =
      [(69421, 2), (69422, 2), (69423, 2)])

/-- Fully split scalar CSR row 145217, above 876787. -/
theorem row_145217 : ordinaryPi (FullData.A.row (145217 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 876787) := ⟨Elkies28.K28Z022.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145217 : Fin 149155) 876787
    Elkies28.K28Z022.datum011.translatedRoot Elkies28.K28Z022.datum012.translatedRoot Elkies28.K28Z022.datum013.translatedRoot
    Elkies28.K28Z022.datum011.exponent Elkies28.K28Z022.datum012.exponent Elkies28.K28Z022.datum013.exponent
    Elkies28.K28Z022.datum011.root Elkies28.K28Z022.datum012.root Elkies28.K28Z022.datum013.root
    69428 69429 69430
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum011 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum011 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum011 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum012 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum012 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum012 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum013 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum013 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum013 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69430, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145217) =
      [(69428, 2), (69429, 2), (69430, 2)])

/-- Fully split scalar CSR row 145218, above 876913. -/
theorem row_145218 : ordinaryPi (FullData.A.row (145218 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 876913) := ⟨Elkies28.K28Z022.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145218 : Fin 149155) 876913
    Elkies28.K28Z022.datum018.translatedRoot Elkies28.K28Z022.datum019.translatedRoot Elkies28.K28Z022.datum020.translatedRoot
    Elkies28.K28Z022.datum018.exponent Elkies28.K28Z022.datum019.exponent Elkies28.K28Z022.datum020.exponent
    Elkies28.K28Z022.datum018.root Elkies28.K28Z022.datum019.root Elkies28.K28Z022.datum020.root
    69435 69436 69437
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum018 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum018 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum018 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum019 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum019 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum019 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum020 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum020 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum020 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69437, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145218) =
      [(69435, 2), (69436, 2), (69437, 2)])

/-- Fully split scalar CSR row 145219, above 877109. -/
theorem row_145219 : ordinaryPi (FullData.A.row (145219 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 877109) := ⟨Elkies28.K28Z022.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145219 : Fin 149155) 877109
    Elkies28.K28Z022.datum027.translatedRoot Elkies28.K28Z022.datum028.translatedRoot Elkies28.K28Z022.datum029.translatedRoot
    Elkies28.K28Z022.datum027.exponent Elkies28.K28Z022.datum028.exponent Elkies28.K28Z022.datum029.exponent
    Elkies28.K28Z022.datum027.root Elkies28.K28Z022.datum028.root Elkies28.K28Z022.datum029.root
    69444 69445 69446
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum027 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum027 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum027 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum028 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum028 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum028 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum029 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum029 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum029 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69446, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145219) =
      [(69444, 2), (69445, 2), (69446, 2)])

/-- Fully split scalar CSR row 145220, above 877111. -/
theorem row_145220 : ordinaryPi (FullData.A.row (145220 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 877111) := ⟨Elkies28.K28Z022.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145220 : Fin 149155) 877111
    Elkies28.K28Z022.datum030.translatedRoot Elkies28.K28Z022.datum031.translatedRoot Elkies28.K28Z022.datum032.translatedRoot
    Elkies28.K28Z022.datum030.exponent Elkies28.K28Z022.datum031.exponent Elkies28.K28Z022.datum032.exponent
    Elkies28.K28Z022.datum030.root Elkies28.K28Z022.datum031.root Elkies28.K28Z022.datum032.root
    69447 69448 69449
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum030 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum030 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum030 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum031 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum031 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum031 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum032 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum032 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum032 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69449, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145220) =
      [(69447, 2), (69448, 2), (69449, 2)])

/-- Fully split scalar CSR row 145221, above 877169. -/
theorem row_145221 : ordinaryPi (FullData.A.row (145221 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 877169) := ⟨Elkies28.K28Z022.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145221 : Fin 149155) 877169
    Elkies28.K28Z022.datum035.translatedRoot Elkies28.K28Z022.datum036.translatedRoot Elkies28.K28Z022.datum037.translatedRoot
    Elkies28.K28Z022.datum035.exponent Elkies28.K28Z022.datum036.exponent Elkies28.K28Z022.datum037.exponent
    Elkies28.K28Z022.datum035.root Elkies28.K28Z022.datum036.root Elkies28.K28Z022.datum037.root
    69452 69453 69454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum035 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum035 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum035 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum036 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum036 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum036 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum037 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum037 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum037 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145221) =
      [(69452, 2), (69453, 2), (69454, 2)])

/-- Fully split scalar CSR row 145222, above 877181. -/
theorem row_145222 : ordinaryPi (FullData.A.row (145222 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 877181) := ⟨Elkies28.K28Z022.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145222 : Fin 149155) 877181
    Elkies28.K28Z022.datum038.translatedRoot Elkies28.K28Z022.datum039.translatedRoot Elkies28.K28Z022.datum040.translatedRoot
    Elkies28.K28Z022.datum038.exponent Elkies28.K28Z022.datum039.exponent Elkies28.K28Z022.datum040.exponent
    Elkies28.K28Z022.datum038.root Elkies28.K28Z022.datum039.root Elkies28.K28Z022.datum040.root
    69455 69456 69457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum038 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum038 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum038 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum039 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum039 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum039 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum040 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum040 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum040 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145222) =
      [(69455, 2), (69456, 2), (69457, 2)])

/-- Fully split scalar CSR row 145223, above 877297. -/
theorem row_145223 : ordinaryPi (FullData.A.row (145223 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 877297) := ⟨Elkies28.K28Z022.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145223 : Fin 149155) 877297
    Elkies28.K28Z022.datum045.translatedRoot Elkies28.K28Z022.datum046.translatedRoot Elkies28.K28Z022.datum047.translatedRoot
    Elkies28.K28Z022.datum045.exponent Elkies28.K28Z022.datum046.exponent Elkies28.K28Z022.datum047.exponent
    Elkies28.K28Z022.datum045.root Elkies28.K28Z022.datum046.root Elkies28.K28Z022.datum047.root
    69462 69463 69464
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum045 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum045 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum045 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum046 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum046 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum046 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum047 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum047 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum047 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69464, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145223) =
      [(69462, 2), (69463, 2), (69464, 2)])

/-- Fully split scalar CSR row 145224, above 877361. -/
theorem row_145224 : ordinaryPi (FullData.A.row (145224 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 877361) := ⟨Elkies28.K28Z022.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145224 : Fin 149155) 877361
    Elkies28.K28Z022.datum051.translatedRoot Elkies28.K28Z022.datum052.translatedRoot Elkies28.K28Z022.datum053.translatedRoot
    Elkies28.K28Z022.datum051.exponent Elkies28.K28Z022.datum052.exponent Elkies28.K28Z022.datum053.exponent
    Elkies28.K28Z022.datum051.root Elkies28.K28Z022.datum052.root Elkies28.K28Z022.datum053.root
    69468 69469 69470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum051 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum051 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum051 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum052 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum052 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum052 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum053 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum053 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum053 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145224) =
      [(69468, 2), (69469, 2), (69470, 2)])

/-- Fully split scalar CSR row 145225, above 877397. -/
theorem row_145225 : ordinaryPi (FullData.A.row (145225 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 877397) := ⟨Elkies28.K28Z022.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145225 : Fin 149155) 877397
    Elkies28.K28Z022.datum056.translatedRoot Elkies28.K28Z022.datum057.translatedRoot Elkies28.K28Z022.datum058.translatedRoot
    Elkies28.K28Z022.datum056.exponent Elkies28.K28Z022.datum057.exponent Elkies28.K28Z022.datum058.exponent
    Elkies28.K28Z022.datum056.root Elkies28.K28Z022.datum057.root Elkies28.K28Z022.datum058.root
    69473 69474 69475
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum056 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum056 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum056 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum057 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum057 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum057 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum058 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum058 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum058 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69475, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145225) =
      [(69473, 2), (69474, 2), (69475, 2)])

/-- Fully split scalar CSR row 145226, above 877531. -/
theorem row_145226 : ordinaryPi (FullData.A.row (145226 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 877531) := ⟨Elkies28.K28Z022.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145226 : Fin 149155) 877531
    Elkies28.K28Z022.datum061.translatedRoot Elkies28.K28Z022.datum062.translatedRoot Elkies28.K28Z022.datum063.translatedRoot
    Elkies28.K28Z022.datum061.exponent Elkies28.K28Z022.datum062.exponent Elkies28.K28Z022.datum063.exponent
    Elkies28.K28Z022.datum061.root Elkies28.K28Z022.datum062.root Elkies28.K28Z022.datum063.root
    69478 69479 69480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum061 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum061 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum061 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum062 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum062 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum062 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum063 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum063 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum063 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145226) =
      [(69478, 2), (69479, 2), (69480, 2)])

/-- Fully split scalar CSR row 145227, above 877609. -/
theorem row_145227 : ordinaryPi (FullData.A.row (145227 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 877609) := ⟨Elkies28.K28Z022.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145227 : Fin 149155) 877609
    Elkies28.K28Z022.datum068.translatedRoot Elkies28.K28Z022.datum069.translatedRoot Elkies28.K28Z022.datum070.translatedRoot
    Elkies28.K28Z022.datum068.exponent Elkies28.K28Z022.datum069.exponent Elkies28.K28Z022.datum070.exponent
    Elkies28.K28Z022.datum068.root Elkies28.K28Z022.datum069.root Elkies28.K28Z022.datum070.root
    69485 69486 69487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum068 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum068 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum068 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum069 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum069 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum069 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum070 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum070 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum070 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145227) =
      [(69485, 2), (69486, 2), (69487, 2)])

/-- Fully split scalar CSR row 145228, above 877817. -/
theorem row_145228 : ordinaryPi (FullData.A.row (145228 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 877817) := ⟨Elkies28.K28Z022.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145228 : Fin 149155) 877817
    Elkies28.K28Z022.datum074.translatedRoot Elkies28.K28Z022.datum075.translatedRoot Elkies28.K28Z022.datum076.translatedRoot
    Elkies28.K28Z022.datum074.exponent Elkies28.K28Z022.datum075.exponent Elkies28.K28Z022.datum076.exponent
    Elkies28.K28Z022.datum074.root Elkies28.K28Z022.datum075.root Elkies28.K28Z022.datum076.root
    69491 69492 69493
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum074 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum074 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum074 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum075 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum075 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum075 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum076 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum076 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum076 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69493, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145228) =
      [(69491, 2), (69492, 2), (69493, 2)])

/-- Fully split scalar CSR row 145229, above 877883. -/
theorem row_145229 : ordinaryPi (FullData.A.row (145229 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 877883) := ⟨Elkies28.K28Z022.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145229 : Fin 149155) 877883
    Elkies28.K28Z022.datum081.translatedRoot Elkies28.K28Z022.datum082.translatedRoot Elkies28.K28Z022.datum083.translatedRoot
    Elkies28.K28Z022.datum081.exponent Elkies28.K28Z022.datum082.exponent Elkies28.K28Z022.datum083.exponent
    Elkies28.K28Z022.datum081.root Elkies28.K28Z022.datum082.root Elkies28.K28Z022.datum083.root
    69498 69499 69500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum081 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum081 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum081 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum082 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum082 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum082 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum083 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum083 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum083 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145229) =
      [(69498, 2), (69499, 2), (69500, 2)])

/-- Fully split scalar CSR row 145230, above 877909. -/
theorem row_145230 : ordinaryPi (FullData.A.row (145230 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 877909) := ⟨Elkies28.K28Z022.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145230 : Fin 149155) 877909
    Elkies28.K28Z022.datum085.translatedRoot Elkies28.K28Z022.datum086.translatedRoot Elkies28.K28Z022.datum087.translatedRoot
    Elkies28.K28Z022.datum085.exponent Elkies28.K28Z022.datum086.exponent Elkies28.K28Z022.datum087.exponent
    Elkies28.K28Z022.datum085.root Elkies28.K28Z022.datum086.root Elkies28.K28Z022.datum087.root
    69502 69503 69504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum085 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum085 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum085 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum086 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum086 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum086 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum087 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum087 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum087 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145230) =
      [(69502, 2), (69503, 2), (69504, 2)])

/-- Fully split scalar CSR row 145231, above 878099. -/
theorem row_145231 : ordinaryPi (FullData.A.row (145231 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 878099) := ⟨Elkies28.K28Z022.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145231 : Fin 149155) 878099
    Elkies28.K28Z022.datum096.translatedRoot Elkies28.K28Z022.datum097.translatedRoot Elkies28.K28Z022.datum098.translatedRoot
    Elkies28.K28Z022.datum096.exponent Elkies28.K28Z022.datum097.exponent Elkies28.K28Z022.datum098.exponent
    Elkies28.K28Z022.datum096.root Elkies28.K28Z022.datum097.root Elkies28.K28Z022.datum098.root
    69513 69514 69515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum096 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum096 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum096 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum097 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum097 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum097 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum098 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum098 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum098 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145231) =
      [(69513, 2), (69514, 2), (69515, 2)])

/-- Fully split scalar CSR row 145232, above 878573. -/
theorem row_145232 : ordinaryPi (FullData.A.row (145232 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 878573) := ⟨Elkies28.K28Z022.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145232 : Fin 149155) 878573
    Elkies28.K28Z022.datum120.translatedRoot Elkies28.K28Z022.datum121.translatedRoot Elkies28.K28Z022.datum122.translatedRoot
    Elkies28.K28Z022.datum120.exponent Elkies28.K28Z022.datum121.exponent Elkies28.K28Z022.datum122.exponent
    Elkies28.K28Z022.datum120.root Elkies28.K28Z022.datum121.root Elkies28.K28Z022.datum122.root
    69537 69538 69539
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum120 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum120 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum120 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum121 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum121 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum121 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum122 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum122 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum122 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69539, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145232) =
      [(69537, 2), (69538, 2), (69539, 2)])

/-- Fully split scalar CSR row 145233, above 878659. -/
theorem row_145233 : ordinaryPi (FullData.A.row (145233 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 878659) := ⟨Elkies28.K28Z022.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145233 : Fin 149155) 878659
    Elkies28.K28Z022.datum125.translatedRoot Elkies28.K28Z022.datum126.translatedRoot Elkies28.K28Z022.datum127.translatedRoot
    Elkies28.K28Z022.datum125.exponent Elkies28.K28Z022.datum126.exponent Elkies28.K28Z022.datum127.exponent
    Elkies28.K28Z022.datum125.root Elkies28.K28Z022.datum126.root Elkies28.K28Z022.datum127.root
    69542 69543 69544
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum125 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum125 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum125 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum126 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum126 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum126 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum127 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum127 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum127 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69544, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145233) =
      [(69542, 2), (69543, 2), (69544, 2)])

/-- Fully split scalar CSR row 145234, above 878663. -/
theorem row_145234 : ordinaryPi (FullData.A.row (145234 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 878663) := ⟨Elkies28.K28Z022.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145234 : Fin 149155) 878663
    Elkies28.K28Z022.datum128.translatedRoot Elkies28.K28Z022.datum129.translatedRoot Elkies28.K28Z022.datum130.translatedRoot
    Elkies28.K28Z022.datum128.exponent Elkies28.K28Z022.datum129.exponent Elkies28.K28Z022.datum130.exponent
    Elkies28.K28Z022.datum128.root Elkies28.K28Z022.datum129.root Elkies28.K28Z022.datum130.root
    69545 69546 69547
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum128 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum128 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum128 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum129 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum129 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum129 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum130 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum130 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum130 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69547, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145234) =
      [(69545, 2), (69546, 2), (69547, 2)])

/-- Fully split scalar CSR row 145235, above 878737. -/
theorem row_145235 : ordinaryPi (FullData.A.row (145235 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 878737) := ⟨Elkies28.K28Z022.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145235 : Fin 149155) 878737
    Elkies28.K28Z022.datum134.translatedRoot Elkies28.K28Z022.datum135.translatedRoot Elkies28.K28Z022.datum136.translatedRoot
    Elkies28.K28Z022.datum134.exponent Elkies28.K28Z022.datum135.exponent Elkies28.K28Z022.datum136.exponent
    Elkies28.K28Z022.datum134.root Elkies28.K28Z022.datum135.root Elkies28.K28Z022.datum136.root
    69551 69552 69553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum134 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum134 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum134 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum135 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum135 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum135 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum136 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum136 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum136 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145235) =
      [(69551, 2), (69552, 2), (69553, 2)])

/-- Fully split scalar CSR row 145236, above 878821. -/
theorem row_145236 : ordinaryPi (FullData.A.row (145236 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 878821) := ⟨Elkies28.K28Z022.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145236 : Fin 149155) 878821
    Elkies28.K28Z022.datum141.translatedRoot Elkies28.K28Z022.datum142.translatedRoot Elkies28.K28Z022.datum143.translatedRoot
    Elkies28.K28Z022.datum141.exponent Elkies28.K28Z022.datum142.exponent Elkies28.K28Z022.datum143.exponent
    Elkies28.K28Z022.datum141.root Elkies28.K28Z022.datum142.root Elkies28.K28Z022.datum143.root
    69558 69559 69560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum141 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum141 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum141 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum142 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum142 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum142 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum143 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum143 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum143 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145236) =
      [(69558, 2), (69559, 2), (69560, 2)])

/-- Fully split scalar CSR row 145237, above 878837. -/
theorem row_145237 : ordinaryPi (FullData.A.row (145237 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 878837) := ⟨Elkies28.K28Z022.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145237 : Fin 149155) 878837
    Elkies28.K28Z022.datum145.translatedRoot Elkies28.K28Z022.datum146.translatedRoot Elkies28.K28Z022.datum147.translatedRoot
    Elkies28.K28Z022.datum145.exponent Elkies28.K28Z022.datum146.exponent Elkies28.K28Z022.datum147.exponent
    Elkies28.K28Z022.datum145.root Elkies28.K28Z022.datum146.root Elkies28.K28Z022.datum147.root
    69562 69563 69564
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum145 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum145 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum145 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum146 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum146 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum146 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum147 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum147 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum147 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69564, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145237) =
      [(69562, 2), (69563, 2), (69564, 2)])

/-- Fully split scalar CSR row 145238, above 878869. -/
theorem row_145238 : ordinaryPi (FullData.A.row (145238 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 878869) := ⟨Elkies28.K28Z022.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145238 : Fin 149155) 878869
    Elkies28.K28Z022.datum150.translatedRoot Elkies28.K28Z022.datum151.translatedRoot Elkies28.K28Z022.datum152.translatedRoot
    Elkies28.K28Z022.datum150.exponent Elkies28.K28Z022.datum151.exponent Elkies28.K28Z022.datum152.exponent
    Elkies28.K28Z022.datum150.root Elkies28.K28Z022.datum151.root Elkies28.K28Z022.datum152.root
    69567 69568 69569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum150 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum150 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum150 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum151 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum151 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum151 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum152 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum152 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum152 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145238) =
      [(69567, 2), (69568, 2), (69569, 2)])

/-- Fully split scalar CSR row 145239, above 878873. -/
theorem row_145239 : ordinaryPi (FullData.A.row (145239 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 878873) := ⟨Elkies28.K28Z022.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145239 : Fin 149155) 878873
    Elkies28.K28Z022.datum153.translatedRoot Elkies28.K28Z022.datum154.translatedRoot Elkies28.K28Z022.datum155.translatedRoot
    Elkies28.K28Z022.datum153.exponent Elkies28.K28Z022.datum154.exponent Elkies28.K28Z022.datum155.exponent
    Elkies28.K28Z022.datum153.root Elkies28.K28Z022.datum154.root Elkies28.K28Z022.datum155.root
    69570 69571 69572
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum153 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum153 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum153 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum154 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum154 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum154 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum155 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum155 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum155 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69572, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145239) =
      [(69570, 2), (69571, 2), (69572, 2)])

/-- Fully split scalar CSR row 145240, above 878929. -/
theorem row_145240 : ordinaryPi (FullData.A.row (145240 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 878929) := ⟨Elkies28.K28Z022.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145240 : Fin 149155) 878929
    Elkies28.K28Z022.datum157.translatedRoot Elkies28.K28Z022.datum158.translatedRoot Elkies28.K28Z022.datum159.translatedRoot
    Elkies28.K28Z022.datum157.exponent Elkies28.K28Z022.datum158.exponent Elkies28.K28Z022.datum159.exponent
    Elkies28.K28Z022.datum157.root Elkies28.K28Z022.datum158.root Elkies28.K28Z022.datum159.root
    69574 69575 69576
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum157 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum157 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum157 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum158 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum158 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum158 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum159 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum159 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum159 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69576, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145240) =
      [(69574, 2), (69575, 2), (69576, 2)])

/-- Fully split scalar CSR row 145241, above 878987. -/
theorem row_145241 : ordinaryPi (FullData.A.row (145241 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 878987) := ⟨Elkies28.K28Z022.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145241 : Fin 149155) 878987
    Elkies28.K28Z022.datum162.translatedRoot Elkies28.K28Z022.datum163.translatedRoot Elkies28.K28Z022.datum164.translatedRoot
    Elkies28.K28Z022.datum162.exponent Elkies28.K28Z022.datum163.exponent Elkies28.K28Z022.datum164.exponent
    Elkies28.K28Z022.datum162.root Elkies28.K28Z022.datum163.root Elkies28.K28Z022.datum164.root
    69579 69580 69581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum162 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum162 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum162 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum163 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum163 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum163 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum164 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum164 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum164 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145241) =
      [(69579, 2), (69580, 2), (69581, 2)])

/-- Fully split scalar CSR row 145242, above 879031. -/
theorem row_145242 : ordinaryPi (FullData.A.row (145242 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879031) := ⟨Elkies28.K28Z022.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145242 : Fin 149155) 879031
    Elkies28.K28Z022.datum166.translatedRoot Elkies28.K28Z022.datum167.translatedRoot Elkies28.K28Z022.datum168.translatedRoot
    Elkies28.K28Z022.datum166.exponent Elkies28.K28Z022.datum167.exponent Elkies28.K28Z022.datum168.exponent
    Elkies28.K28Z022.datum166.root Elkies28.K28Z022.datum167.root Elkies28.K28Z022.datum168.root
    69583 69584 69585
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum166 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum166 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum166 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum167 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum167 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum167 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum168 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum168 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum168 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69585, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145242) =
      [(69583, 2), (69584, 2), (69585, 2)])

/-- Fully split scalar CSR row 145243, above 879143. -/
theorem row_145243 : ordinaryPi (FullData.A.row (145243 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879143) := ⟨Elkies28.K28Z022.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145243 : Fin 149155) 879143
    Elkies28.K28Z022.datum175.translatedRoot Elkies28.K28Z022.datum176.translatedRoot Elkies28.K28Z022.datum177.translatedRoot
    Elkies28.K28Z022.datum175.exponent Elkies28.K28Z022.datum176.exponent Elkies28.K28Z022.datum177.exponent
    Elkies28.K28Z022.datum175.root Elkies28.K28Z022.datum176.root Elkies28.K28Z022.datum177.root
    69592 69593 69594
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum175 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum175 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum175 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum176 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum176 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum176 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum177 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum177 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum177 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69594, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145243) =
      [(69592, 2), (69593, 2), (69594, 2)])

/-- Fully split scalar CSR row 145244, above 879169. -/
theorem row_145244 : ordinaryPi (FullData.A.row (145244 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879169) := ⟨Elkies28.K28Z022.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145244 : Fin 149155) 879169
    Elkies28.K28Z022.datum178.translatedRoot Elkies28.K28Z022.datum179.translatedRoot Elkies28.K28Z022.datum180.translatedRoot
    Elkies28.K28Z022.datum178.exponent Elkies28.K28Z022.datum179.exponent Elkies28.K28Z022.datum180.exponent
    Elkies28.K28Z022.datum178.root Elkies28.K28Z022.datum179.root Elkies28.K28Z022.datum180.root
    69595 69596 69597
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum178 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum178 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum178 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum179 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum179 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum179 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum180 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum180 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum180 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69597, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145244) =
      [(69595, 2), (69596, 2), (69597, 2)])

/-- Fully split scalar CSR row 145245, above 879199. -/
theorem row_145245 : ordinaryPi (FullData.A.row (145245 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 879199) := ⟨Elkies28.K28Z022.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145245 : Fin 149155) 879199
    Elkies28.K28Z022.datum182.translatedRoot Elkies28.K28Z022.datum183.translatedRoot Elkies28.K28Z022.datum184.translatedRoot
    Elkies28.K28Z022.datum182.exponent Elkies28.K28Z022.datum183.exponent Elkies28.K28Z022.datum184.exponent
    Elkies28.K28Z022.datum182.root Elkies28.K28Z022.datum183.root Elkies28.K28Z022.datum184.root
    69599 69600 69601
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum182 ∈ Elkies28.K28C347.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum182 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum182 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum183 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum183 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum183 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum184 ∈ Elkies28.K28C348.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum184 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum184 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69601, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145245) =
      [(69599, 2), (69600, 2), (69601, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
