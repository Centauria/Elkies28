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
/-- Fully split scalar CSR row 144546, above 822541. -/
theorem row_144546 : ordinaryPi (FullData.A.row (144546 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822541) := ⟨Elkies28.K28Z017.datum999.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144546 : Fin 149155) 822541
    Elkies28.K28Z017.datum999.translatedRoot Elkies28.K28Z018.datum000.translatedRoot Elkies28.K28Z018.datum001.translatedRoot
    Elkies28.K28Z017.datum999.exponent Elkies28.K28Z018.datum000.exponent Elkies28.K28Z018.datum001.exponent
    Elkies28.K28Z017.datum999.root Elkies28.K28Z018.datum000.root Elkies28.K28Z018.datum001.root
    65416 65417 65418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum999 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum999 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum999 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum000 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum000 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum000 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum001 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum001 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum001 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144546) =
      [(65416, 2), (65417, 2), (65418, 2)])

/-- Fully split scalar CSR row 144547, above 822587. -/
theorem row_144547 : ordinaryPi (FullData.A.row (144547 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822587) := ⟨Elkies28.K28Z018.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144547 : Fin 149155) 822587
    Elkies28.K28Z018.datum004.translatedRoot Elkies28.K28Z018.datum005.translatedRoot Elkies28.K28Z018.datum006.translatedRoot
    Elkies28.K28Z018.datum004.exponent Elkies28.K28Z018.datum005.exponent Elkies28.K28Z018.datum006.exponent
    Elkies28.K28Z018.datum004.root Elkies28.K28Z018.datum005.root Elkies28.K28Z018.datum006.root
    65421 65422 65423
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum004 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum004 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum004 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum005 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum005 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum005 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum006 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum006 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum006 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65423, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144547) =
      [(65421, 2), (65422, 2), (65423, 2)])

/-- Fully split scalar CSR row 144548, above 822607. -/
theorem row_144548 : ordinaryPi (FullData.A.row (144548 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822607) := ⟨Elkies28.K28Z018.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144548 : Fin 149155) 822607
    Elkies28.K28Z018.datum009.translatedRoot Elkies28.K28Z018.datum010.translatedRoot Elkies28.K28Z018.datum011.translatedRoot
    Elkies28.K28Z018.datum009.exponent Elkies28.K28Z018.datum010.exponent Elkies28.K28Z018.datum011.exponent
    Elkies28.K28Z018.datum009.root Elkies28.K28Z018.datum010.root Elkies28.K28Z018.datum011.root
    65426 65427 65428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum009 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum009 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum009 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum010 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum010 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum010 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum011 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum011 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum011 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144548) =
      [(65426, 2), (65427, 2), (65428, 2)])

/-- Fully split scalar CSR row 144549, above 822611. -/
theorem row_144549 : ordinaryPi (FullData.A.row (144549 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822611) := ⟨Elkies28.K28Z018.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144549 : Fin 149155) 822611
    Elkies28.K28Z018.datum012.translatedRoot Elkies28.K28Z018.datum013.translatedRoot Elkies28.K28Z018.datum014.translatedRoot
    Elkies28.K28Z018.datum012.exponent Elkies28.K28Z018.datum013.exponent Elkies28.K28Z018.datum014.exponent
    Elkies28.K28Z018.datum012.root Elkies28.K28Z018.datum013.root Elkies28.K28Z018.datum014.root
    65429 65430 65431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum012 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum012 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum012 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum013 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum013 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum013 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum014 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum014 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum014 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144549) =
      [(65429, 2), (65430, 2), (65431, 2)])

/-- Fully split scalar CSR row 144550, above 822673. -/
theorem row_144550 : ordinaryPi (FullData.A.row (144550 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822673) := ⟨Elkies28.K28Z018.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144550 : Fin 149155) 822673
    Elkies28.K28Z018.datum018.translatedRoot Elkies28.K28Z018.datum019.translatedRoot Elkies28.K28Z018.datum020.translatedRoot
    Elkies28.K28Z018.datum018.exponent Elkies28.K28Z018.datum019.exponent Elkies28.K28Z018.datum020.exponent
    Elkies28.K28Z018.datum018.root Elkies28.K28Z018.datum019.root Elkies28.K28Z018.datum020.root
    65435 65436 65437
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum018 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum018 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum018 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum019 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum019 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum019 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum020 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum020 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum020 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65437, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144550) =
      [(65435, 2), (65436, 2), (65437, 2)])

/-- Fully split scalar CSR row 144551, above 822683. -/
theorem row_144551 : ordinaryPi (FullData.A.row (144551 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822683) := ⟨Elkies28.K28Z018.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144551 : Fin 149155) 822683
    Elkies28.K28Z018.datum021.translatedRoot Elkies28.K28Z018.datum022.translatedRoot Elkies28.K28Z018.datum023.translatedRoot
    Elkies28.K28Z018.datum021.exponent Elkies28.K28Z018.datum022.exponent Elkies28.K28Z018.datum023.exponent
    Elkies28.K28Z018.datum021.root Elkies28.K28Z018.datum022.root Elkies28.K28Z018.datum023.root
    65438 65439 65440
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum021 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum021 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum021 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum022 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum022 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum022 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum023 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum023 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum023 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65440, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144551) =
      [(65438, 2), (65439, 2), (65440, 2)])

/-- Fully split scalar CSR row 144552, above 822721. -/
theorem row_144552 : ordinaryPi (FullData.A.row (144552 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822721) := ⟨Elkies28.K28Z018.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144552 : Fin 149155) 822721
    Elkies28.K28Z018.datum025.translatedRoot Elkies28.K28Z018.datum026.translatedRoot Elkies28.K28Z018.datum027.translatedRoot
    Elkies28.K28Z018.datum025.exponent Elkies28.K28Z018.datum026.exponent Elkies28.K28Z018.datum027.exponent
    Elkies28.K28Z018.datum025.root Elkies28.K28Z018.datum026.root Elkies28.K28Z018.datum027.root
    65442 65443 65444
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum025 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum025 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum025 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum026 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum026 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum026 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum027 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum027 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum027 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65444, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144552) =
      [(65442, 2), (65443, 2), (65444, 2)])

/-- Fully split scalar CSR row 144553, above 822791. -/
theorem row_144553 : ordinaryPi (FullData.A.row (144553 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822791) := ⟨Elkies28.K28Z018.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144553 : Fin 149155) 822791
    Elkies28.K28Z018.datum030.translatedRoot Elkies28.K28Z018.datum031.translatedRoot Elkies28.K28Z018.datum032.translatedRoot
    Elkies28.K28Z018.datum030.exponent Elkies28.K28Z018.datum031.exponent Elkies28.K28Z018.datum032.exponent
    Elkies28.K28Z018.datum030.root Elkies28.K28Z018.datum031.root Elkies28.K28Z018.datum032.root
    65447 65448 65449
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum030 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum030 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum030 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum031 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum031 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum031 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum032 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum032 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum032 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65449, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144553) =
      [(65447, 2), (65448, 2), (65449, 2)])

/-- Fully split scalar CSR row 144554, above 822803. -/
theorem row_144554 : ordinaryPi (FullData.A.row (144554 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822803) := ⟨Elkies28.K28Z018.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144554 : Fin 149155) 822803
    Elkies28.K28Z018.datum033.translatedRoot Elkies28.K28Z018.datum034.translatedRoot Elkies28.K28Z018.datum035.translatedRoot
    Elkies28.K28Z018.datum033.exponent Elkies28.K28Z018.datum034.exponent Elkies28.K28Z018.datum035.exponent
    Elkies28.K28Z018.datum033.root Elkies28.K28Z018.datum034.root Elkies28.K28Z018.datum035.root
    65450 65451 65452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum033 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum033 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum033 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum034 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum034 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum034 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum035 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum035 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum035 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144554) =
      [(65450, 2), (65451, 2), (65452, 2)])

/-- Fully split scalar CSR row 144555, above 822823. -/
theorem row_144555 : ordinaryPi (FullData.A.row (144555 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822823) := ⟨Elkies28.K28Z018.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144555 : Fin 149155) 822823
    Elkies28.K28Z018.datum036.translatedRoot Elkies28.K28Z018.datum037.translatedRoot Elkies28.K28Z018.datum038.translatedRoot
    Elkies28.K28Z018.datum036.exponent Elkies28.K28Z018.datum037.exponent Elkies28.K28Z018.datum038.exponent
    Elkies28.K28Z018.datum036.root Elkies28.K28Z018.datum037.root Elkies28.K28Z018.datum038.root
    65453 65454 65455
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum036 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum036 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum036 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum037 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum037 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum037 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum038 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum038 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum038 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65455, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144555) =
      [(65453, 2), (65454, 2), (65455, 2)])

/-- Fully split scalar CSR row 144556, above 822839. -/
theorem row_144556 : ordinaryPi (FullData.A.row (144556 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822839) := ⟨Elkies28.K28Z018.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144556 : Fin 149155) 822839
    Elkies28.K28Z018.datum039.translatedRoot Elkies28.K28Z018.datum040.translatedRoot Elkies28.K28Z018.datum041.translatedRoot
    Elkies28.K28Z018.datum039.exponent Elkies28.K28Z018.datum040.exponent Elkies28.K28Z018.datum041.exponent
    Elkies28.K28Z018.datum039.root Elkies28.K28Z018.datum040.root Elkies28.K28Z018.datum041.root
    65456 65457 65458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum039 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum039 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum039 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum040 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum040 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum040 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum041 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum041 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum041 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144556) =
      [(65456, 2), (65457, 2), (65458, 2)])

/-- Fully split scalar CSR row 144557, above 822881. -/
theorem row_144557 : ordinaryPi (FullData.A.row (144557 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822881) := ⟨Elkies28.K28Z018.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144557 : Fin 149155) 822881
    Elkies28.K28Z018.datum043.translatedRoot Elkies28.K28Z018.datum044.translatedRoot Elkies28.K28Z018.datum045.translatedRoot
    Elkies28.K28Z018.datum043.exponent Elkies28.K28Z018.datum044.exponent Elkies28.K28Z018.datum045.exponent
    Elkies28.K28Z018.datum043.root Elkies28.K28Z018.datum044.root Elkies28.K28Z018.datum045.root
    65460 65461 65462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum043 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum043 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum043 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum044 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum044 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum044 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum045 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum045 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum045 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144557) =
      [(65460, 2), (65461, 2), (65462, 2)])

/-- Fully split scalar CSR row 144558, above 822973. -/
theorem row_144558 : ordinaryPi (FullData.A.row (144558 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 822973) := ⟨Elkies28.K28Z018.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144558 : Fin 149155) 822973
    Elkies28.K28Z018.datum049.translatedRoot Elkies28.K28Z018.datum050.translatedRoot Elkies28.K28Z018.datum051.translatedRoot
    Elkies28.K28Z018.datum049.exponent Elkies28.K28Z018.datum050.exponent Elkies28.K28Z018.datum051.exponent
    Elkies28.K28Z018.datum049.root Elkies28.K28Z018.datum050.root Elkies28.K28Z018.datum051.root
    65466 65467 65468
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum049 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum049 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum049 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum050 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum050 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum050 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum051 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum051 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum051 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65468, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144558) =
      [(65466, 2), (65467, 2), (65468, 2)])

/-- Fully split scalar CSR row 144559, above 823169. -/
theorem row_144559 : ordinaryPi (FullData.A.row (144559 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 823169) := ⟨Elkies28.K28Z018.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144559 : Fin 149155) 823169
    Elkies28.K28Z018.datum058.translatedRoot Elkies28.K28Z018.datum059.translatedRoot Elkies28.K28Z018.datum060.translatedRoot
    Elkies28.K28Z018.datum058.exponent Elkies28.K28Z018.datum059.exponent Elkies28.K28Z018.datum060.exponent
    Elkies28.K28Z018.datum058.root Elkies28.K28Z018.datum059.root Elkies28.K28Z018.datum060.root
    65475 65476 65477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum058 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum058 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum058 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum059 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum059 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum059 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum060 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum060 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum060 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144559) =
      [(65475, 2), (65476, 2), (65477, 2)])

/-- Fully split scalar CSR row 144560, above 823231. -/
theorem row_144560 : ordinaryPi (FullData.A.row (144560 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 823231) := ⟨Elkies28.K28Z018.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144560 : Fin 149155) 823231
    Elkies28.K28Z018.datum064.translatedRoot Elkies28.K28Z018.datum065.translatedRoot Elkies28.K28Z018.datum066.translatedRoot
    Elkies28.K28Z018.datum064.exponent Elkies28.K28Z018.datum065.exponent Elkies28.K28Z018.datum066.exponent
    Elkies28.K28Z018.datum064.root Elkies28.K28Z018.datum065.root Elkies28.K28Z018.datum066.root
    65481 65482 65483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum064 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum064 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum064 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum065 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum065 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum065 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum066 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum066 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum066 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144560) =
      [(65481, 2), (65482, 2), (65483, 2)])

/-- Fully split scalar CSR row 144561, above 823243. -/
theorem row_144561 : ordinaryPi (FullData.A.row (144561 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 823243) := ⟨Elkies28.K28Z018.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144561 : Fin 149155) 823243
    Elkies28.K28Z018.datum068.translatedRoot Elkies28.K28Z018.datum069.translatedRoot Elkies28.K28Z018.datum070.translatedRoot
    Elkies28.K28Z018.datum068.exponent Elkies28.K28Z018.datum069.exponent Elkies28.K28Z018.datum070.exponent
    Elkies28.K28Z018.datum068.root Elkies28.K28Z018.datum069.root Elkies28.K28Z018.datum070.root
    65485 65486 65487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum068 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum068 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum068 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum069 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum069 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum069 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum070 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum070 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum070 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144561) =
      [(65485, 2), (65486, 2), (65487, 2)])

/-- Fully split scalar CSR row 144562, above 823399. -/
theorem row_144562 : ordinaryPi (FullData.A.row (144562 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 823399) := ⟨Elkies28.K28Z018.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144562 : Fin 149155) 823399
    Elkies28.K28Z018.datum080.translatedRoot Elkies28.K28Z018.datum081.translatedRoot Elkies28.K28Z018.datum082.translatedRoot
    Elkies28.K28Z018.datum080.exponent Elkies28.K28Z018.datum081.exponent Elkies28.K28Z018.datum082.exponent
    Elkies28.K28Z018.datum080.root Elkies28.K28Z018.datum081.root Elkies28.K28Z018.datum082.root
    65497 65498 65499
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum080 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum080 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum080 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum081 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum081 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum081 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum082 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum082 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum082 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65499, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144562) =
      [(65497, 2), (65498, 2), (65499, 2)])

/-- Fully split scalar CSR row 144563, above 823481. -/
theorem row_144563 : ordinaryPi (FullData.A.row (144563 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 823481) := ⟨Elkies28.K28Z018.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144563 : Fin 149155) 823481
    Elkies28.K28Z018.datum083.translatedRoot Elkies28.K28Z018.datum084.translatedRoot Elkies28.K28Z018.datum085.translatedRoot
    Elkies28.K28Z018.datum083.exponent Elkies28.K28Z018.datum084.exponent Elkies28.K28Z018.datum085.exponent
    Elkies28.K28Z018.datum083.root Elkies28.K28Z018.datum084.root Elkies28.K28Z018.datum085.root
    65500 65501 65502
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum083 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum083 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum083 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum084 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum084 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum084 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum085 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum085 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum085 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65502, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144563) =
      [(65500, 2), (65501, 2), (65502, 2)])

/-- Fully split scalar CSR row 144564, above 823483. -/
theorem row_144564 : ordinaryPi (FullData.A.row (144564 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 823483) := ⟨Elkies28.K28Z018.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144564 : Fin 149155) 823483
    Elkies28.K28Z018.datum086.translatedRoot Elkies28.K28Z018.datum087.translatedRoot Elkies28.K28Z018.datum088.translatedRoot
    Elkies28.K28Z018.datum086.exponent Elkies28.K28Z018.datum087.exponent Elkies28.K28Z018.datum088.exponent
    Elkies28.K28Z018.datum086.root Elkies28.K28Z018.datum087.root Elkies28.K28Z018.datum088.root
    65503 65504 65505
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum086 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum086 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum086 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum087 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum087 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum087 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum088 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum088 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum088 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65505, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144564) =
      [(65503, 2), (65504, 2), (65505, 2)])

/-- Fully split scalar CSR row 144565, above 823499. -/
theorem row_144565 : ordinaryPi (FullData.A.row (144565 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 823499) := ⟨Elkies28.K28Z018.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144565 : Fin 149155) 823499
    Elkies28.K28Z018.datum090.translatedRoot Elkies28.K28Z018.datum091.translatedRoot Elkies28.K28Z018.datum092.translatedRoot
    Elkies28.K28Z018.datum090.exponent Elkies28.K28Z018.datum091.exponent Elkies28.K28Z018.datum092.exponent
    Elkies28.K28Z018.datum090.root Elkies28.K28Z018.datum091.root Elkies28.K28Z018.datum092.root
    65507 65508 65509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum090 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum090 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum090 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum091 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum091 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum091 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum092 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum092 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum092 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144565) =
      [(65507, 2), (65508, 2), (65509, 2)])

/-- Fully split scalar CSR row 144566, above 823637. -/
theorem row_144566 : ordinaryPi (FullData.A.row (144566 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 823637) := ⟨Elkies28.K28Z018.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144566 : Fin 149155) 823637
    Elkies28.K28Z018.datum100.translatedRoot Elkies28.K28Z018.datum101.translatedRoot Elkies28.K28Z018.datum102.translatedRoot
    Elkies28.K28Z018.datum100.exponent Elkies28.K28Z018.datum101.exponent Elkies28.K28Z018.datum102.exponent
    Elkies28.K28Z018.datum100.root Elkies28.K28Z018.datum101.root Elkies28.K28Z018.datum102.root
    65517 65518 65519
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum100 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum100 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum100 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum101 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum101 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum101 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum102 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum102 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum102 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65519, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144566) =
      [(65517, 2), (65518, 2), (65519, 2)])

/-- Fully split scalar CSR row 144567, above 823759. -/
theorem row_144567 : ordinaryPi (FullData.A.row (144567 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 823759) := ⟨Elkies28.K28Z018.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144567 : Fin 149155) 823759
    Elkies28.K28Z018.datum110.translatedRoot Elkies28.K28Z018.datum111.translatedRoot Elkies28.K28Z018.datum112.translatedRoot
    Elkies28.K28Z018.datum110.exponent Elkies28.K28Z018.datum111.exponent Elkies28.K28Z018.datum112.exponent
    Elkies28.K28Z018.datum110.root Elkies28.K28Z018.datum111.root Elkies28.K28Z018.datum112.root
    65527 65528 65529
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum110 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum110 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum110 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum111 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum111 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum111 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum112 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum112 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum112 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65529, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144567) =
      [(65527, 2), (65528, 2), (65529, 2)])

/-- Fully split scalar CSR row 144568, above 823789. -/
theorem row_144568 : ordinaryPi (FullData.A.row (144568 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 823789) := ⟨Elkies28.K28Z018.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144568 : Fin 149155) 823789
    Elkies28.K28Z018.datum115.translatedRoot Elkies28.K28Z018.datum116.translatedRoot Elkies28.K28Z018.datum117.translatedRoot
    Elkies28.K28Z018.datum115.exponent Elkies28.K28Z018.datum116.exponent Elkies28.K28Z018.datum117.exponent
    Elkies28.K28Z018.datum115.root Elkies28.K28Z018.datum116.root Elkies28.K28Z018.datum117.root
    65532 65533 65534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum115 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum115 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum115 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum116 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum116 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum116 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum117 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum117 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum117 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144568) =
      [(65532, 2), (65533, 2), (65534, 2)])

/-- Fully split scalar CSR row 144569, above 823843. -/
theorem row_144569 : ordinaryPi (FullData.A.row (144569 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 823843) := ⟨Elkies28.K28Z018.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144569 : Fin 149155) 823843
    Elkies28.K28Z018.datum121.translatedRoot Elkies28.K28Z018.datum122.translatedRoot Elkies28.K28Z018.datum123.translatedRoot
    Elkies28.K28Z018.datum121.exponent Elkies28.K28Z018.datum122.exponent Elkies28.K28Z018.datum123.exponent
    Elkies28.K28Z018.datum121.root Elkies28.K28Z018.datum122.root Elkies28.K28Z018.datum123.root
    65538 65539 65540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum121 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum121 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum121 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum122 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum122 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum122 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum123 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum123 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum123 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144569) =
      [(65538, 2), (65539, 2), (65540, 2)])

/-- Fully split scalar CSR row 144570, above 823981. -/
theorem row_144570 : ordinaryPi (FullData.A.row (144570 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 823981) := ⟨Elkies28.K28Z018.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144570 : Fin 149155) 823981
    Elkies28.K28Z018.datum128.translatedRoot Elkies28.K28Z018.datum129.translatedRoot Elkies28.K28Z018.datum130.translatedRoot
    Elkies28.K28Z018.datum128.exponent Elkies28.K28Z018.datum129.exponent Elkies28.K28Z018.datum130.exponent
    Elkies28.K28Z018.datum128.root Elkies28.K28Z018.datum129.root Elkies28.K28Z018.datum130.root
    65545 65546 65547
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum128 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum128 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum128 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum129 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum129 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum129 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum130 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum130 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum130 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65547, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144570) =
      [(65545, 2), (65546, 2), (65547, 2)])

/-- Fully split scalar CSR row 144571, above 824017. -/
theorem row_144571 : ordinaryPi (FullData.A.row (144571 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 824017) := ⟨Elkies28.K28Z018.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144571 : Fin 149155) 824017
    Elkies28.K28Z018.datum132.translatedRoot Elkies28.K28Z018.datum133.translatedRoot Elkies28.K28Z018.datum134.translatedRoot
    Elkies28.K28Z018.datum132.exponent Elkies28.K28Z018.datum133.exponent Elkies28.K28Z018.datum134.exponent
    Elkies28.K28Z018.datum132.root Elkies28.K28Z018.datum133.root Elkies28.K28Z018.datum134.root
    65549 65550 65551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum132 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum132 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum132 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum133 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum133 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum133 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum134 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum134 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum134 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144571) =
      [(65549, 2), (65550, 2), (65551, 2)])

/-- Fully split scalar CSR row 144572, above 824029. -/
theorem row_144572 : ordinaryPi (FullData.A.row (144572 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 824029) := ⟨Elkies28.K28Z018.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144572 : Fin 149155) 824029
    Elkies28.K28Z018.datum135.translatedRoot Elkies28.K28Z018.datum136.translatedRoot Elkies28.K28Z018.datum137.translatedRoot
    Elkies28.K28Z018.datum135.exponent Elkies28.K28Z018.datum136.exponent Elkies28.K28Z018.datum137.exponent
    Elkies28.K28Z018.datum135.root Elkies28.K28Z018.datum136.root Elkies28.K28Z018.datum137.root
    65552 65553 65554
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum135 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum135 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum135 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum136 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum136 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum136 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum137 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum137 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum137 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65554, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144572) =
      [(65552, 2), (65553, 2), (65554, 2)])

/-- Fully split scalar CSR row 144573, above 824231. -/
theorem row_144573 : ordinaryPi (FullData.A.row (144573 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 824231) := ⟨Elkies28.K28Z018.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144573 : Fin 149155) 824231
    Elkies28.K28Z018.datum146.translatedRoot Elkies28.K28Z018.datum147.translatedRoot Elkies28.K28Z018.datum148.translatedRoot
    Elkies28.K28Z018.datum146.exponent Elkies28.K28Z018.datum147.exponent Elkies28.K28Z018.datum148.exponent
    Elkies28.K28Z018.datum146.root Elkies28.K28Z018.datum147.root Elkies28.K28Z018.datum148.root
    65563 65564 65565
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum146 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum146 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum146 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum147 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum147 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum147 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum148 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum148 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum148 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65565, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144573) =
      [(65563, 2), (65564, 2), (65565, 2)])

/-- Fully split scalar CSR row 144574, above 824233. -/
theorem row_144574 : ordinaryPi (FullData.A.row (144574 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 824233) := ⟨Elkies28.K28Z018.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144574 : Fin 149155) 824233
    Elkies28.K28Z018.datum149.translatedRoot Elkies28.K28Z018.datum150.translatedRoot Elkies28.K28Z018.datum151.translatedRoot
    Elkies28.K28Z018.datum149.exponent Elkies28.K28Z018.datum150.exponent Elkies28.K28Z018.datum151.exponent
    Elkies28.K28Z018.datum149.root Elkies28.K28Z018.datum150.root Elkies28.K28Z018.datum151.root
    65566 65567 65568
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum149 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum149 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum149 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum150 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum150 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum150 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum151 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum151 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum151 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65568, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144574) =
      [(65566, 2), (65567, 2), (65568, 2)])

/-- Fully split scalar CSR row 144575, above 824339. -/
theorem row_144575 : ordinaryPi (FullData.A.row (144575 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 824339) := ⟨Elkies28.K28Z018.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144575 : Fin 149155) 824339
    Elkies28.K28Z018.datum154.translatedRoot Elkies28.K28Z018.datum155.translatedRoot Elkies28.K28Z018.datum156.translatedRoot
    Elkies28.K28Z018.datum154.exponent Elkies28.K28Z018.datum155.exponent Elkies28.K28Z018.datum156.exponent
    Elkies28.K28Z018.datum154.root Elkies28.K28Z018.datum155.root Elkies28.K28Z018.datum156.root
    65571 65572 65573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum154 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum154 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum154 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum155 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum155 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum155 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum156 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum156 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum156 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144575) =
      [(65571, 2), (65572, 2), (65573, 2)])

/-- Fully split scalar CSR row 144576, above 824401. -/
theorem row_144576 : ordinaryPi (FullData.A.row (144576 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 824401) := ⟨Elkies28.K28Z018.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144576 : Fin 149155) 824401
    Elkies28.K28Z018.datum158.translatedRoot Elkies28.K28Z018.datum159.translatedRoot Elkies28.K28Z018.datum160.translatedRoot
    Elkies28.K28Z018.datum158.exponent Elkies28.K28Z018.datum159.exponent Elkies28.K28Z018.datum160.exponent
    Elkies28.K28Z018.datum158.root Elkies28.K28Z018.datum159.root Elkies28.K28Z018.datum160.root
    65575 65576 65577
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum158 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum158 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum158 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum159 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum159 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum159 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum160 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum160 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum160 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65577, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144576) =
      [(65575, 2), (65576, 2), (65577, 2)])

/-- Fully split scalar CSR row 144577, above 824419. -/
theorem row_144577 : ordinaryPi (FullData.A.row (144577 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 824419) := ⟨Elkies28.K28Z018.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144577 : Fin 149155) 824419
    Elkies28.K28Z018.datum161.translatedRoot Elkies28.K28Z018.datum162.translatedRoot Elkies28.K28Z018.datum163.translatedRoot
    Elkies28.K28Z018.datum161.exponent Elkies28.K28Z018.datum162.exponent Elkies28.K28Z018.datum163.exponent
    Elkies28.K28Z018.datum161.root Elkies28.K28Z018.datum162.root Elkies28.K28Z018.datum163.root
    65578 65579 65580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum161 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum161 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum161 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum162 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum162 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum162 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum163 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum163 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum163 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144577) =
      [(65578, 2), (65579, 2), (65580, 2)])

/-- Fully split scalar CSR row 144578, above 824443. -/
theorem row_144578 : ordinaryPi (FullData.A.row (144578 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 824443) := ⟨Elkies28.K28Z018.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144578 : Fin 149155) 824443
    Elkies28.K28Z018.datum165.translatedRoot Elkies28.K28Z018.datum166.translatedRoot Elkies28.K28Z018.datum167.translatedRoot
    Elkies28.K28Z018.datum165.exponent Elkies28.K28Z018.datum166.exponent Elkies28.K28Z018.datum167.exponent
    Elkies28.K28Z018.datum165.root Elkies28.K28Z018.datum166.root Elkies28.K28Z018.datum167.root
    65582 65583 65584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum165 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum165 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum165 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum166 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum166 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum166 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum167 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum167 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum167 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144578) =
      [(65582, 2), (65583, 2), (65584, 2)])

/-- Fully split scalar CSR row 144579, above 824563. -/
theorem row_144579 : ordinaryPi (FullData.A.row (144579 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 824563) := ⟨Elkies28.K28Z018.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144579 : Fin 149155) 824563
    Elkies28.K28Z018.datum172.translatedRoot Elkies28.K28Z018.datum173.translatedRoot Elkies28.K28Z018.datum174.translatedRoot
    Elkies28.K28Z018.datum172.exponent Elkies28.K28Z018.datum173.exponent Elkies28.K28Z018.datum174.exponent
    Elkies28.K28Z018.datum172.root Elkies28.K28Z018.datum173.root Elkies28.K28Z018.datum174.root
    65589 65590 65591
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum172 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum172 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum172 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum173 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum173 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum173 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum174 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum174 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum174 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65591, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144579) =
      [(65589, 2), (65590, 2), (65591, 2)])

/-- Fully split scalar CSR row 144580, above 824641. -/
theorem row_144580 : ordinaryPi (FullData.A.row (144580 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 824641) := ⟨Elkies28.K28Z018.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144580 : Fin 149155) 824641
    Elkies28.K28Z018.datum176.translatedRoot Elkies28.K28Z018.datum177.translatedRoot Elkies28.K28Z018.datum178.translatedRoot
    Elkies28.K28Z018.datum176.exponent Elkies28.K28Z018.datum177.exponent Elkies28.K28Z018.datum178.exponent
    Elkies28.K28Z018.datum176.root Elkies28.K28Z018.datum177.root Elkies28.K28Z018.datum178.root
    65593 65594 65595
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum176 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum176 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum176 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum177 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum177 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum177 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum178 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum178 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum178 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65595, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144580) =
      [(65593, 2), (65594, 2), (65595, 2)])

/-- Fully split scalar CSR row 144581, above 824669. -/
theorem row_144581 : ordinaryPi (FullData.A.row (144581 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 824669) := ⟨Elkies28.K28Z018.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144581 : Fin 149155) 824669
    Elkies28.K28Z018.datum181.translatedRoot Elkies28.K28Z018.datum182.translatedRoot Elkies28.K28Z018.datum183.translatedRoot
    Elkies28.K28Z018.datum181.exponent Elkies28.K28Z018.datum182.exponent Elkies28.K28Z018.datum183.exponent
    Elkies28.K28Z018.datum181.root Elkies28.K28Z018.datum182.root Elkies28.K28Z018.datum183.root
    65598 65599 65600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum181 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum181 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum181 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum182 ∈ Elkies28.K28C327.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum182 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum182 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum183 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum183 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum183 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144581) =
      [(65598, 2), (65599, 2), (65600, 2)])

/-- Fully split scalar CSR row 144582, above 824741. -/
theorem row_144582 : ordinaryPi (FullData.A.row (144582 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 824741) := ⟨Elkies28.K28Z018.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144582 : Fin 149155) 824741
    Elkies28.K28Z018.datum187.translatedRoot Elkies28.K28Z018.datum188.translatedRoot Elkies28.K28Z018.datum189.translatedRoot
    Elkies28.K28Z018.datum187.exponent Elkies28.K28Z018.datum188.exponent Elkies28.K28Z018.datum189.exponent
    Elkies28.K28Z018.datum187.root Elkies28.K28Z018.datum188.root Elkies28.K28Z018.datum189.root
    65604 65605 65606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum187 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum187 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum187 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum188 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum188 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum188 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum189 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum189 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum189 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144582) =
      [(65604, 2), (65605, 2), (65606, 2)])

/-- Fully split scalar CSR row 144583, above 824749. -/
theorem row_144583 : ordinaryPi (FullData.A.row (144583 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 824749) := ⟨Elkies28.K28Z018.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144583 : Fin 149155) 824749
    Elkies28.K28Z018.datum190.translatedRoot Elkies28.K28Z018.datum191.translatedRoot Elkies28.K28Z018.datum192.translatedRoot
    Elkies28.K28Z018.datum190.exponent Elkies28.K28Z018.datum191.exponent Elkies28.K28Z018.datum192.exponent
    Elkies28.K28Z018.datum190.root Elkies28.K28Z018.datum191.root Elkies28.K28Z018.datum192.root
    65607 65608 65609
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum190 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum190 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum190 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum191 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum191 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum191 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum192 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum192 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum192 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65609, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144583) =
      [(65607, 2), (65608, 2), (65609, 2)])

/-- Fully split scalar CSR row 144584, above 824801. -/
theorem row_144584 : ordinaryPi (FullData.A.row (144584 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 824801) := ⟨Elkies28.K28Z018.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144584 : Fin 149155) 824801
    Elkies28.K28Z018.datum195.translatedRoot Elkies28.K28Z018.datum196.translatedRoot Elkies28.K28Z018.datum197.translatedRoot
    Elkies28.K28Z018.datum195.exponent Elkies28.K28Z018.datum196.exponent Elkies28.K28Z018.datum197.exponent
    Elkies28.K28Z018.datum195.root Elkies28.K28Z018.datum196.root Elkies28.K28Z018.datum197.root
    65612 65613 65614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum195 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum195 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum195 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum196 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum196 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum196 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum197 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum197 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum197 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144584) =
      [(65612, 2), (65613, 2), (65614, 2)])

/-- Fully split scalar CSR row 144585, above 824921. -/
theorem row_144585 : ordinaryPi (FullData.A.row (144585 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 824921) := ⟨Elkies28.K28Z018.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144585 : Fin 149155) 824921
    Elkies28.K28Z018.datum203.translatedRoot Elkies28.K28Z018.datum204.translatedRoot Elkies28.K28Z018.datum205.translatedRoot
    Elkies28.K28Z018.datum203.exponent Elkies28.K28Z018.datum204.exponent Elkies28.K28Z018.datum205.exponent
    Elkies28.K28Z018.datum203.root Elkies28.K28Z018.datum204.root Elkies28.K28Z018.datum205.root
    65620 65621 65622
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum203 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum203 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum203 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum204 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum204 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum204 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum205 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum205 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum205 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65622, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144585) =
      [(65620, 2), (65621, 2), (65622, 2)])

/-- Fully split scalar CSR row 144586, above 825067. -/
theorem row_144586 : ordinaryPi (FullData.A.row (144586 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 825067) := ⟨Elkies28.K28Z018.datum218.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144586 : Fin 149155) 825067
    Elkies28.K28Z018.datum218.translatedRoot Elkies28.K28Z018.datum219.translatedRoot Elkies28.K28Z018.datum220.translatedRoot
    Elkies28.K28Z018.datum218.exponent Elkies28.K28Z018.datum219.exponent Elkies28.K28Z018.datum220.exponent
    Elkies28.K28Z018.datum218.root Elkies28.K28Z018.datum219.root Elkies28.K28Z018.datum220.root
    65635 65636 65637
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum218 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum218 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum218 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum219 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum219 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum219 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum220 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum220 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum220 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65637, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144586) =
      [(65635, 2), (65636, 2), (65637, 2)])

/-- Fully split scalar CSR row 144587, above 825131. -/
theorem row_144587 : ordinaryPi (FullData.A.row (144587 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 825131) := ⟨Elkies28.K28Z018.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144587 : Fin 149155) 825131
    Elkies28.K28Z018.datum224.translatedRoot Elkies28.K28Z018.datum225.translatedRoot Elkies28.K28Z018.datum226.translatedRoot
    Elkies28.K28Z018.datum224.exponent Elkies28.K28Z018.datum225.exponent Elkies28.K28Z018.datum226.exponent
    Elkies28.K28Z018.datum224.root Elkies28.K28Z018.datum225.root Elkies28.K28Z018.datum226.root
    65641 65642 65643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum224 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum224 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum224 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum225 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum225 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum225 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum226 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum226 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum226 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144587) =
      [(65641, 2), (65642, 2), (65643, 2)])

/-- Fully split scalar CSR row 144588, above 825241. -/
theorem row_144588 : ordinaryPi (FullData.A.row (144588 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 825241) := ⟨Elkies28.K28Z018.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144588 : Fin 149155) 825241
    Elkies28.K28Z018.datum232.translatedRoot Elkies28.K28Z018.datum233.translatedRoot Elkies28.K28Z018.datum234.translatedRoot
    Elkies28.K28Z018.datum232.exponent Elkies28.K28Z018.datum233.exponent Elkies28.K28Z018.datum234.exponent
    Elkies28.K28Z018.datum232.root Elkies28.K28Z018.datum233.root Elkies28.K28Z018.datum234.root
    65649 65650 65651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum232 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum232 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum232 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum233 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum233 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum233 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum234 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum234 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum234 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144588) =
      [(65649, 2), (65650, 2), (65651, 2)])

/-- Fully split scalar CSR row 144589, above 825281. -/
theorem row_144589 : ordinaryPi (FullData.A.row (144589 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 825281) := ⟨Elkies28.K28Z018.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144589 : Fin 149155) 825281
    Elkies28.K28Z018.datum236.translatedRoot Elkies28.K28Z018.datum237.translatedRoot Elkies28.K28Z018.datum238.translatedRoot
    Elkies28.K28Z018.datum236.exponent Elkies28.K28Z018.datum237.exponent Elkies28.K28Z018.datum238.exponent
    Elkies28.K28Z018.datum236.root Elkies28.K28Z018.datum237.root Elkies28.K28Z018.datum238.root
    65653 65654 65655
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum236 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum236 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum236 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum237 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum237 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum237 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum238 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum238 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum238 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65655, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144589) =
      [(65653, 2), (65654, 2), (65655, 2)])

/-- Fully split scalar CSR row 144590, above 825467. -/
theorem row_144590 : ordinaryPi (FullData.A.row (144590 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 825467) := ⟨Elkies28.K28Z018.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144590 : Fin 149155) 825467
    Elkies28.K28Z018.datum247.translatedRoot Elkies28.K28Z018.datum248.translatedRoot Elkies28.K28Z018.datum249.translatedRoot
    Elkies28.K28Z018.datum247.exponent Elkies28.K28Z018.datum248.exponent Elkies28.K28Z018.datum249.exponent
    Elkies28.K28Z018.datum247.root Elkies28.K28Z018.datum248.root Elkies28.K28Z018.datum249.root
    65664 65665 65666
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum247 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum247 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum247 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum248 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum248 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum248 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum249 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum249 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum249 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65666, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144590) =
      [(65664, 2), (65665, 2), (65666, 2)])

/-- Fully split scalar CSR row 144591, above 825551. -/
theorem row_144591 : ordinaryPi (FullData.A.row (144591 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 825551) := ⟨Elkies28.K28Z018.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144591 : Fin 149155) 825551
    Elkies28.K28Z018.datum252.translatedRoot Elkies28.K28Z018.datum253.translatedRoot Elkies28.K28Z018.datum254.translatedRoot
    Elkies28.K28Z018.datum252.exponent Elkies28.K28Z018.datum253.exponent Elkies28.K28Z018.datum254.exponent
    Elkies28.K28Z018.datum252.root Elkies28.K28Z018.datum253.root Elkies28.K28Z018.datum254.root
    65669 65670 65671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum252 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum252 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum252 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum253 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum253 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum253 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum254 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum254 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum254 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144591) =
      [(65669, 2), (65670, 2), (65671, 2)])

/-- Fully split scalar CSR row 144592, above 825577. -/
theorem row_144592 : ordinaryPi (FullData.A.row (144592 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 825577) := ⟨Elkies28.K28Z018.datum255.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144592 : Fin 149155) 825577
    Elkies28.K28Z018.datum255.translatedRoot Elkies28.K28Z018.datum256.translatedRoot Elkies28.K28Z018.datum257.translatedRoot
    Elkies28.K28Z018.datum255.exponent Elkies28.K28Z018.datum256.exponent Elkies28.K28Z018.datum257.exponent
    Elkies28.K28Z018.datum255.root Elkies28.K28Z018.datum256.root Elkies28.K28Z018.datum257.root
    65672 65673 65674
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum255 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum255 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum255 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum256 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum256 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum256 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum257 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum257 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum257 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65674, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144592) =
      [(65672, 2), (65673, 2), (65674, 2)])

/-- Fully split scalar CSR row 144593, above 825611. -/
theorem row_144593 : ordinaryPi (FullData.A.row (144593 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 825611) := ⟨Elkies28.K28Z018.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144593 : Fin 149155) 825611
    Elkies28.K28Z018.datum259.translatedRoot Elkies28.K28Z018.datum260.translatedRoot Elkies28.K28Z018.datum261.translatedRoot
    Elkies28.K28Z018.datum259.exponent Elkies28.K28Z018.datum260.exponent Elkies28.K28Z018.datum261.exponent
    Elkies28.K28Z018.datum259.root Elkies28.K28Z018.datum260.root Elkies28.K28Z018.datum261.root
    65676 65677 65678
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum259 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum259 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum259 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum260 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum260 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum260 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum261 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum261 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum261 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65678, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144593) =
      [(65676, 2), (65677, 2), (65678, 2)])

/-- Fully split scalar CSR row 144594, above 825647. -/
theorem row_144594 : ordinaryPi (FullData.A.row (144594 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 825647) := ⟨Elkies28.K28Z018.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144594 : Fin 149155) 825647
    Elkies28.K28Z018.datum263.translatedRoot Elkies28.K28Z018.datum264.translatedRoot Elkies28.K28Z018.datum265.translatedRoot
    Elkies28.K28Z018.datum263.exponent Elkies28.K28Z018.datum264.exponent Elkies28.K28Z018.datum265.exponent
    Elkies28.K28Z018.datum263.root Elkies28.K28Z018.datum264.root Elkies28.K28Z018.datum265.root
    65680 65681 65682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum263 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum263 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum263 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum264 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum264 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum264 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum265 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum265 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum265 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144594) =
      [(65680, 2), (65681, 2), (65682, 2)])

/-- Fully split scalar CSR row 144595, above 825739. -/
theorem row_144595 : ordinaryPi (FullData.A.row (144595 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 825739) := ⟨Elkies28.K28Z018.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144595 : Fin 149155) 825739
    Elkies28.K28Z018.datum269.translatedRoot Elkies28.K28Z018.datum270.translatedRoot Elkies28.K28Z018.datum271.translatedRoot
    Elkies28.K28Z018.datum269.exponent Elkies28.K28Z018.datum270.exponent Elkies28.K28Z018.datum271.exponent
    Elkies28.K28Z018.datum269.root Elkies28.K28Z018.datum270.root Elkies28.K28Z018.datum271.root
    65686 65687 65688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum269 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum269 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum269 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum270 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum270 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum270 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum271 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum271 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum271 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144595) =
      [(65686, 2), (65687, 2), (65688, 2)])

/-- Fully split scalar CSR row 144596, above 825883. -/
theorem row_144596 : ordinaryPi (FullData.A.row (144596 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 825883) := ⟨Elkies28.K28Z018.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144596 : Fin 149155) 825883
    Elkies28.K28Z018.datum278.translatedRoot Elkies28.K28Z018.datum279.translatedRoot Elkies28.K28Z018.datum280.translatedRoot
    Elkies28.K28Z018.datum278.exponent Elkies28.K28Z018.datum279.exponent Elkies28.K28Z018.datum280.exponent
    Elkies28.K28Z018.datum278.root Elkies28.K28Z018.datum279.root Elkies28.K28Z018.datum280.root
    65695 65696 65697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum278 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum278 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum278 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum279 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum279 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum279 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum280 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum280 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum280 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144596) =
      [(65695, 2), (65696, 2), (65697, 2)])

/-- Fully split scalar CSR row 144597, above 825919. -/
theorem row_144597 : ordinaryPi (FullData.A.row (144597 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 825919) := ⟨Elkies28.K28Z018.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144597 : Fin 149155) 825919
    Elkies28.K28Z018.datum281.translatedRoot Elkies28.K28Z018.datum282.translatedRoot Elkies28.K28Z018.datum283.translatedRoot
    Elkies28.K28Z018.datum281.exponent Elkies28.K28Z018.datum282.exponent Elkies28.K28Z018.datum283.exponent
    Elkies28.K28Z018.datum281.root Elkies28.K28Z018.datum282.root Elkies28.K28Z018.datum283.root
    65698 65699 65700
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum281 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum281 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum281 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum282 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum282 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum282 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum283 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum283 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum283 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65700, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144597) =
      [(65698, 2), (65699, 2), (65700, 2)])

/-- Fully split scalar CSR row 144598, above 825971. -/
theorem row_144598 : ordinaryPi (FullData.A.row (144598 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 825971) := ⟨Elkies28.K28Z018.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144598 : Fin 149155) 825971
    Elkies28.K28Z018.datum286.translatedRoot Elkies28.K28Z018.datum287.translatedRoot Elkies28.K28Z018.datum288.translatedRoot
    Elkies28.K28Z018.datum286.exponent Elkies28.K28Z018.datum287.exponent Elkies28.K28Z018.datum288.exponent
    Elkies28.K28Z018.datum286.root Elkies28.K28Z018.datum287.root Elkies28.K28Z018.datum288.root
    65703 65704 65705
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum286 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum286 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum286 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum287 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum287 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum287 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum288 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum288 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum288 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65705, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144598) =
      [(65703, 2), (65704, 2), (65705, 2)])

/-- Fully split scalar CSR row 144599, above 826211. -/
theorem row_144599 : ordinaryPi (FullData.A.row (144599 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 826211) := ⟨Elkies28.K28Z018.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144599 : Fin 149155) 826211
    Elkies28.K28Z018.datum301.translatedRoot Elkies28.K28Z018.datum302.translatedRoot Elkies28.K28Z018.datum303.translatedRoot
    Elkies28.K28Z018.datum301.exponent Elkies28.K28Z018.datum302.exponent Elkies28.K28Z018.datum303.exponent
    Elkies28.K28Z018.datum301.root Elkies28.K28Z018.datum302.root Elkies28.K28Z018.datum303.root
    65718 65719 65720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum301 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum301 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum301 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum302 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum302 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum302 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum303 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum303 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum303 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144599) =
      [(65718, 2), (65719, 2), (65720, 2)])

/-- Fully split scalar CSR row 144600, above 826391. -/
theorem row_144600 : ordinaryPi (FullData.A.row (144600 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 826391) := ⟨Elkies28.K28Z018.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144600 : Fin 149155) 826391
    Elkies28.K28Z018.datum312.translatedRoot Elkies28.K28Z018.datum313.translatedRoot Elkies28.K28Z018.datum314.translatedRoot
    Elkies28.K28Z018.datum312.exponent Elkies28.K28Z018.datum313.exponent Elkies28.K28Z018.datum314.exponent
    Elkies28.K28Z018.datum312.root Elkies28.K28Z018.datum313.root Elkies28.K28Z018.datum314.root
    65729 65730 65731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum312 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum312 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum312 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum313 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum313 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum313 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum314 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum314 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum314 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144600) =
      [(65729, 2), (65730, 2), (65731, 2)])

/-- Fully split scalar CSR row 144601, above 826453. -/
theorem row_144601 : ordinaryPi (FullData.A.row (144601 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 826453) := ⟨Elkies28.K28Z018.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144601 : Fin 149155) 826453
    Elkies28.K28Z018.datum318.translatedRoot Elkies28.K28Z018.datum319.translatedRoot Elkies28.K28Z018.datum320.translatedRoot
    Elkies28.K28Z018.datum318.exponent Elkies28.K28Z018.datum319.exponent Elkies28.K28Z018.datum320.exponent
    Elkies28.K28Z018.datum318.root Elkies28.K28Z018.datum319.root Elkies28.K28Z018.datum320.root
    65735 65736 65737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum318 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum318 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum318 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum319 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum319 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum319 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum320 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum320 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum320 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144601) =
      [(65735, 2), (65736, 2), (65737, 2)])

/-- Fully split scalar CSR row 144602, above 826583. -/
theorem row_144602 : ordinaryPi (FullData.A.row (144602 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 826583) := ⟨Elkies28.K28Z018.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144602 : Fin 149155) 826583
    Elkies28.K28Z018.datum326.translatedRoot Elkies28.K28Z018.datum327.translatedRoot Elkies28.K28Z018.datum328.translatedRoot
    Elkies28.K28Z018.datum326.exponent Elkies28.K28Z018.datum327.exponent Elkies28.K28Z018.datum328.exponent
    Elkies28.K28Z018.datum326.root Elkies28.K28Z018.datum327.root Elkies28.K28Z018.datum328.root
    65743 65744 65745
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum326 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum326 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum326 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum327 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum327 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum327 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum328 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum328 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum328 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65745, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144602) =
      [(65743, 2), (65744, 2), (65745, 2)])

/-- Fully split scalar CSR row 144603, above 826603. -/
theorem row_144603 : ordinaryPi (FullData.A.row (144603 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 826603) := ⟨Elkies28.K28Z018.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144603 : Fin 149155) 826603
    Elkies28.K28Z018.datum329.translatedRoot Elkies28.K28Z018.datum330.translatedRoot Elkies28.K28Z018.datum331.translatedRoot
    Elkies28.K28Z018.datum329.exponent Elkies28.K28Z018.datum330.exponent Elkies28.K28Z018.datum331.exponent
    Elkies28.K28Z018.datum329.root Elkies28.K28Z018.datum330.root Elkies28.K28Z018.datum331.root
    65746 65747 65748
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum329 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum329 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum329 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum330 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum330 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum330 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum331 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum331 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum331 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65748, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144603) =
      [(65746, 2), (65747, 2), (65748, 2)])

/-- Fully split scalar CSR row 144604, above 826759. -/
theorem row_144604 : ordinaryPi (FullData.A.row (144604 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 826759) := ⟨Elkies28.K28Z018.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144604 : Fin 149155) 826759
    Elkies28.K28Z018.datum343.translatedRoot Elkies28.K28Z018.datum344.translatedRoot Elkies28.K28Z018.datum345.translatedRoot
    Elkies28.K28Z018.datum343.exponent Elkies28.K28Z018.datum344.exponent Elkies28.K28Z018.datum345.exponent
    Elkies28.K28Z018.datum343.root Elkies28.K28Z018.datum344.root Elkies28.K28Z018.datum345.root
    65760 65761 65762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum343 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum343 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum343 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum344 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum344 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum344 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum345 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum345 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum345 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144604) =
      [(65760, 2), (65761, 2), (65762, 2)])

/-- Fully split scalar CSR row 144605, above 826811. -/
theorem row_144605 : ordinaryPi (FullData.A.row (144605 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 826811) := ⟨Elkies28.K28Z018.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144605 : Fin 149155) 826811
    Elkies28.K28Z018.datum348.translatedRoot Elkies28.K28Z018.datum349.translatedRoot Elkies28.K28Z018.datum350.translatedRoot
    Elkies28.K28Z018.datum348.exponent Elkies28.K28Z018.datum349.exponent Elkies28.K28Z018.datum350.exponent
    Elkies28.K28Z018.datum348.root Elkies28.K28Z018.datum349.root Elkies28.K28Z018.datum350.root
    65765 65766 65767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum348 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum348 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum348 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum349 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum349 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum349 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum350 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum350 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum350 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144605) =
      [(65765, 2), (65766, 2), (65767, 2)])

/-- Fully split scalar CSR row 144606, above 826831. -/
theorem row_144606 : ordinaryPi (FullData.A.row (144606 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 826831) := ⟨Elkies28.K28Z018.datum351.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144606 : Fin 149155) 826831
    Elkies28.K28Z018.datum351.translatedRoot Elkies28.K28Z018.datum352.translatedRoot Elkies28.K28Z018.datum353.translatedRoot
    Elkies28.K28Z018.datum351.exponent Elkies28.K28Z018.datum352.exponent Elkies28.K28Z018.datum353.exponent
    Elkies28.K28Z018.datum351.root Elkies28.K28Z018.datum352.root Elkies28.K28Z018.datum353.root
    65768 65769 65770
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum351 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum351 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum351 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum352 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum352 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum352 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum353 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum353 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum353 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65770, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144606) =
      [(65768, 2), (65769, 2), (65770, 2)])

/-- Fully split scalar CSR row 144607, above 826883. -/
theorem row_144607 : ordinaryPi (FullData.A.row (144607 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 826883) := ⟨Elkies28.K28Z018.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144607 : Fin 149155) 826883
    Elkies28.K28Z018.datum356.translatedRoot Elkies28.K28Z018.datum357.translatedRoot Elkies28.K28Z018.datum358.translatedRoot
    Elkies28.K28Z018.datum356.exponent Elkies28.K28Z018.datum357.exponent Elkies28.K28Z018.datum358.exponent
    Elkies28.K28Z018.datum356.root Elkies28.K28Z018.datum357.root Elkies28.K28Z018.datum358.root
    65773 65774 65775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum356 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum356 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum356 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum357 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum357 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum357 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum358 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum358 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum358 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144607) =
      [(65773, 2), (65774, 2), (65775, 2)])

/-- Fully split scalar CSR row 144608, above 826907. -/
theorem row_144608 : ordinaryPi (FullData.A.row (144608 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 826907) := ⟨Elkies28.K28Z018.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144608 : Fin 149155) 826907
    Elkies28.K28Z018.datum359.translatedRoot Elkies28.K28Z018.datum360.translatedRoot Elkies28.K28Z018.datum361.translatedRoot
    Elkies28.K28Z018.datum359.exponent Elkies28.K28Z018.datum360.exponent Elkies28.K28Z018.datum361.exponent
    Elkies28.K28Z018.datum359.root Elkies28.K28Z018.datum360.root Elkies28.K28Z018.datum361.root
    65776 65777 65778
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum359 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum359 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum359 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum360 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum360 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum360 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum361 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum361 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum361 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65778, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144608) =
      [(65776, 2), (65777, 2), (65778, 2)])

/-- Fully split scalar CSR row 144609, above 826927. -/
theorem row_144609 : ordinaryPi (FullData.A.row (144609 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 826927) := ⟨Elkies28.K28Z018.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144609 : Fin 149155) 826927
    Elkies28.K28Z018.datum363.translatedRoot Elkies28.K28Z018.datum364.translatedRoot Elkies28.K28Z018.datum365.translatedRoot
    Elkies28.K28Z018.datum363.exponent Elkies28.K28Z018.datum364.exponent Elkies28.K28Z018.datum365.exponent
    Elkies28.K28Z018.datum363.root Elkies28.K28Z018.datum364.root Elkies28.K28Z018.datum365.root
    65780 65781 65782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum363 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum363 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum363 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum364 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum364 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum364 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum365 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum365 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum365 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144609) =
      [(65780, 2), (65781, 2), (65782, 2)])

/-- Fully split scalar CSR row 144610, above 827009. -/
theorem row_144610 : ordinaryPi (FullData.A.row (144610 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 827009) := ⟨Elkies28.K28Z018.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144610 : Fin 149155) 827009
    Elkies28.K28Z018.datum372.translatedRoot Elkies28.K28Z018.datum373.translatedRoot Elkies28.K28Z018.datum374.translatedRoot
    Elkies28.K28Z018.datum372.exponent Elkies28.K28Z018.datum373.exponent Elkies28.K28Z018.datum374.exponent
    Elkies28.K28Z018.datum372.root Elkies28.K28Z018.datum373.root Elkies28.K28Z018.datum374.root
    65789 65790 65791
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum372 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum372 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum372 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum373 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum373 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum373 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum374 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum374 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum374 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65791, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144610) =
      [(65789, 2), (65790, 2), (65791, 2)])

/-- Fully split scalar CSR row 144611, above 827143. -/
theorem row_144611 : ordinaryPi (FullData.A.row (144611 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 827143) := ⟨Elkies28.K28Z018.datum380.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144611 : Fin 149155) 827143
    Elkies28.K28Z018.datum380.translatedRoot Elkies28.K28Z018.datum381.translatedRoot Elkies28.K28Z018.datum382.translatedRoot
    Elkies28.K28Z018.datum380.exponent Elkies28.K28Z018.datum381.exponent Elkies28.K28Z018.datum382.exponent
    Elkies28.K28Z018.datum380.root Elkies28.K28Z018.datum381.root Elkies28.K28Z018.datum382.root
    65797 65798 65799
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum380 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum380 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum380 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum381 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum381 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum381 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum382 ∈ Elkies28.K28C328.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum382 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum382 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65799, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144611) =
      [(65797, 2), (65798, 2), (65799, 2)])

/-- Fully split scalar CSR row 144612, above 827227. -/
theorem row_144612 : ordinaryPi (FullData.A.row (144612 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 827227) := ⟨Elkies28.K28Z018.datum385.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144612 : Fin 149155) 827227
    Elkies28.K28Z018.datum385.translatedRoot Elkies28.K28Z018.datum386.translatedRoot Elkies28.K28Z018.datum387.translatedRoot
    Elkies28.K28Z018.datum385.exponent Elkies28.K28Z018.datum386.exponent Elkies28.K28Z018.datum387.exponent
    Elkies28.K28Z018.datum385.root Elkies28.K28Z018.datum386.root Elkies28.K28Z018.datum387.root
    65802 65803 65804
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum385 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum385 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum385 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum386 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum386 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum386 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum387 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum387 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum387 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65804, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144612) =
      [(65802, 2), (65803, 2), (65804, 2)])

/-- Fully split scalar CSR row 144613, above 827389. -/
theorem row_144613 : ordinaryPi (FullData.A.row (144613 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 827389) := ⟨Elkies28.K28Z018.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144613 : Fin 149155) 827389
    Elkies28.K28Z018.datum394.translatedRoot Elkies28.K28Z018.datum395.translatedRoot Elkies28.K28Z018.datum396.translatedRoot
    Elkies28.K28Z018.datum394.exponent Elkies28.K28Z018.datum395.exponent Elkies28.K28Z018.datum396.exponent
    Elkies28.K28Z018.datum394.root Elkies28.K28Z018.datum395.root Elkies28.K28Z018.datum396.root
    65811 65812 65813
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum394 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum394 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum394 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum395 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum395 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum395 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum396 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum396 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum396 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65813, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144613) =
      [(65811, 2), (65812, 2), (65813, 2)])

/-- Fully split scalar CSR row 144614, above 827429. -/
theorem row_144614 : ordinaryPi (FullData.A.row (144614 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 827429) := ⟨Elkies28.K28Z018.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144614 : Fin 149155) 827429
    Elkies28.K28Z018.datum399.translatedRoot Elkies28.K28Z018.datum400.translatedRoot Elkies28.K28Z018.datum401.translatedRoot
    Elkies28.K28Z018.datum399.exponent Elkies28.K28Z018.datum400.exponent Elkies28.K28Z018.datum401.exponent
    Elkies28.K28Z018.datum399.root Elkies28.K28Z018.datum400.root Elkies28.K28Z018.datum401.root
    65816 65817 65818
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum399 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum399 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum399 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum400 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum400 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum400 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum401 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum401 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum401 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65818, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144614) =
      [(65816, 2), (65817, 2), (65818, 2)])

/-- Fully split scalar CSR row 144615, above 827443. -/
theorem row_144615 : ordinaryPi (FullData.A.row (144615 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 827443) := ⟨Elkies28.K28Z018.datum402.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144615 : Fin 149155) 827443
    Elkies28.K28Z018.datum402.translatedRoot Elkies28.K28Z018.datum403.translatedRoot Elkies28.K28Z018.datum404.translatedRoot
    Elkies28.K28Z018.datum402.exponent Elkies28.K28Z018.datum403.exponent Elkies28.K28Z018.datum404.exponent
    Elkies28.K28Z018.datum402.root Elkies28.K28Z018.datum403.root Elkies28.K28Z018.datum404.root
    65819 65820 65821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum402 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum402 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum402 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum403 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum403 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum403 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum404 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum404 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum404 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144615) =
      [(65819, 2), (65820, 2), (65821, 2)])

/-- Fully split scalar CSR row 144616, above 827549. -/
theorem row_144616 : ordinaryPi (FullData.A.row (144616 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 827549) := ⟨Elkies28.K28Z018.datum408.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144616 : Fin 149155) 827549
    Elkies28.K28Z018.datum408.translatedRoot Elkies28.K28Z018.datum409.translatedRoot Elkies28.K28Z018.datum410.translatedRoot
    Elkies28.K28Z018.datum408.exponent Elkies28.K28Z018.datum409.exponent Elkies28.K28Z018.datum410.exponent
    Elkies28.K28Z018.datum408.root Elkies28.K28Z018.datum409.root Elkies28.K28Z018.datum410.root
    65825 65826 65827
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum408 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum408 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum408 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum409 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum409 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum409 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum410 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum410 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum410 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65827, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144616) =
      [(65825, 2), (65826, 2), (65827, 2)])

/-- Fully split scalar CSR row 144617, above 827639. -/
theorem row_144617 : ordinaryPi (FullData.A.row (144617 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 827639) := ⟨Elkies28.K28Z018.datum414.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144617 : Fin 149155) 827639
    Elkies28.K28Z018.datum414.translatedRoot Elkies28.K28Z018.datum415.translatedRoot Elkies28.K28Z018.datum416.translatedRoot
    Elkies28.K28Z018.datum414.exponent Elkies28.K28Z018.datum415.exponent Elkies28.K28Z018.datum416.exponent
    Elkies28.K28Z018.datum414.root Elkies28.K28Z018.datum415.root Elkies28.K28Z018.datum416.root
    65831 65832 65833
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum414 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum414 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum414 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum414 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum414 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum415 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum415 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum415 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum416 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum416 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum416 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65833, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144617) =
      [(65831, 2), (65832, 2), (65833, 2)])

/-- Fully split scalar CSR row 144618, above 827719. -/
theorem row_144618 : ordinaryPi (FullData.A.row (144618 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 827719) := ⟨Elkies28.K28Z018.datum421.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144618 : Fin 149155) 827719
    Elkies28.K28Z018.datum421.translatedRoot Elkies28.K28Z018.datum422.translatedRoot Elkies28.K28Z018.datum423.translatedRoot
    Elkies28.K28Z018.datum421.exponent Elkies28.K28Z018.datum422.exponent Elkies28.K28Z018.datum423.exponent
    Elkies28.K28Z018.datum421.root Elkies28.K28Z018.datum422.root Elkies28.K28Z018.datum423.root
    65838 65839 65840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum421 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum421 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum421 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum422 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum422 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum422 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum423 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum423 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum423 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144618) =
      [(65838, 2), (65839, 2), (65840, 2)])

/-- Fully split scalar CSR row 144619, above 827821. -/
theorem row_144619 : ordinaryPi (FullData.A.row (144619 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 827821) := ⟨Elkies28.K28Z018.datum428.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144619 : Fin 149155) 827821
    Elkies28.K28Z018.datum428.translatedRoot Elkies28.K28Z018.datum429.translatedRoot Elkies28.K28Z018.datum430.translatedRoot
    Elkies28.K28Z018.datum428.exponent Elkies28.K28Z018.datum429.exponent Elkies28.K28Z018.datum430.exponent
    Elkies28.K28Z018.datum428.root Elkies28.K28Z018.datum429.root Elkies28.K28Z018.datum430.root
    65845 65846 65847
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum428 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum428 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum428 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum429 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum429 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum429 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum430 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum430 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum430 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65847, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144619) =
      [(65845, 2), (65846, 2), (65847, 2)])

/-- Fully split scalar CSR row 144620, above 827843. -/
theorem row_144620 : ordinaryPi (FullData.A.row (144620 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 827843) := ⟨Elkies28.K28Z018.datum432.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144620 : Fin 149155) 827843
    Elkies28.K28Z018.datum432.translatedRoot Elkies28.K28Z018.datum433.translatedRoot Elkies28.K28Z018.datum434.translatedRoot
    Elkies28.K28Z018.datum432.exponent Elkies28.K28Z018.datum433.exponent Elkies28.K28Z018.datum434.exponent
    Elkies28.K28Z018.datum432.root Elkies28.K28Z018.datum433.root Elkies28.K28Z018.datum434.root
    65849 65850 65851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum432 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum432 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum432 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum433 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum433 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum433 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum434 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum434 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum434 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144620) =
      [(65849, 2), (65850, 2), (65851, 2)])

/-- Fully split scalar CSR row 144621, above 827987. -/
theorem row_144621 : ordinaryPi (FullData.A.row (144621 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 827987) := ⟨Elkies28.K28Z018.datum443.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144621 : Fin 149155) 827987
    Elkies28.K28Z018.datum443.translatedRoot Elkies28.K28Z018.datum444.translatedRoot Elkies28.K28Z018.datum445.translatedRoot
    Elkies28.K28Z018.datum443.exponent Elkies28.K28Z018.datum444.exponent Elkies28.K28Z018.datum445.exponent
    Elkies28.K28Z018.datum443.root Elkies28.K28Z018.datum444.root Elkies28.K28Z018.datum445.root
    65860 65861 65862
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum443 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum443 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum443 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum444 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum444 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum444 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum445 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum445 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum445 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65862, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144621) =
      [(65860, 2), (65861, 2), (65862, 2)])

/-- Fully split scalar CSR row 144622, above 828011. -/
theorem row_144622 : ordinaryPi (FullData.A.row (144622 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 828011) := ⟨Elkies28.K28Z018.datum447.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144622 : Fin 149155) 828011
    Elkies28.K28Z018.datum447.translatedRoot Elkies28.K28Z018.datum448.translatedRoot Elkies28.K28Z018.datum449.translatedRoot
    Elkies28.K28Z018.datum447.exponent Elkies28.K28Z018.datum448.exponent Elkies28.K28Z018.datum449.exponent
    Elkies28.K28Z018.datum447.root Elkies28.K28Z018.datum448.root Elkies28.K28Z018.datum449.root
    65864 65865 65866
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum447 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum447 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum447 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum448 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum448 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum448 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum449 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum449 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum449 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65866, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144622) =
      [(65864, 2), (65865, 2), (65866, 2)])

/-- Fully split scalar CSR row 144623, above 828133. -/
theorem row_144623 : ordinaryPi (FullData.A.row (144623 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 828133) := ⟨Elkies28.K28Z018.datum457.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144623 : Fin 149155) 828133
    Elkies28.K28Z018.datum457.translatedRoot Elkies28.K28Z018.datum458.translatedRoot Elkies28.K28Z018.datum459.translatedRoot
    Elkies28.K28Z018.datum457.exponent Elkies28.K28Z018.datum458.exponent Elkies28.K28Z018.datum459.exponent
    Elkies28.K28Z018.datum457.root Elkies28.K28Z018.datum458.root Elkies28.K28Z018.datum459.root
    65874 65875 65876
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum457 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum457 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum457 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum458 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum458 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum458 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum459 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum459 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum459 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65876, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144623) =
      [(65874, 2), (65875, 2), (65876, 2)])

/-- Fully split scalar CSR row 144624, above 828169. -/
theorem row_144624 : ordinaryPi (FullData.A.row (144624 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 828169) := ⟨Elkies28.K28Z018.datum460.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144624 : Fin 149155) 828169
    Elkies28.K28Z018.datum460.translatedRoot Elkies28.K28Z018.datum461.translatedRoot Elkies28.K28Z018.datum462.translatedRoot
    Elkies28.K28Z018.datum460.exponent Elkies28.K28Z018.datum461.exponent Elkies28.K28Z018.datum462.exponent
    Elkies28.K28Z018.datum460.root Elkies28.K28Z018.datum461.root Elkies28.K28Z018.datum462.root
    65877 65878 65879
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum460 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum460 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum460 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum461 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum461 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum461 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum462 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum462 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum462 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65879, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144624) =
      [(65877, 2), (65878, 2), (65879, 2)])

/-- Fully split scalar CSR row 144625, above 828209. -/
theorem row_144625 : ordinaryPi (FullData.A.row (144625 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 828209) := ⟨Elkies28.K28Z018.datum464.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144625 : Fin 149155) 828209
    Elkies28.K28Z018.datum464.translatedRoot Elkies28.K28Z018.datum465.translatedRoot Elkies28.K28Z018.datum466.translatedRoot
    Elkies28.K28Z018.datum464.exponent Elkies28.K28Z018.datum465.exponent Elkies28.K28Z018.datum466.exponent
    Elkies28.K28Z018.datum464.root Elkies28.K28Z018.datum465.root Elkies28.K28Z018.datum466.root
    65881 65882 65883
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum464 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum464 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum464 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum465 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum465 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum465 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum466 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum466 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum466 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum466 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum466 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65883, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144625) =
      [(65881, 2), (65882, 2), (65883, 2)])

/-- Fully split scalar CSR row 144626, above 828371. -/
theorem row_144626 : ordinaryPi (FullData.A.row (144626 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 828371) := ⟨Elkies28.K28Z018.datum470.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144626 : Fin 149155) 828371
    Elkies28.K28Z018.datum470.translatedRoot Elkies28.K28Z018.datum471.translatedRoot Elkies28.K28Z018.datum472.translatedRoot
    Elkies28.K28Z018.datum470.exponent Elkies28.K28Z018.datum471.exponent Elkies28.K28Z018.datum472.exponent
    Elkies28.K28Z018.datum470.root Elkies28.K28Z018.datum471.root Elkies28.K28Z018.datum472.root
    65887 65888 65889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum470 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum470 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum470 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum471 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum471 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum471 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum472 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum472 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum472 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144626) =
      [(65887, 2), (65888, 2), (65889, 2)])

/-- Fully split scalar CSR row 144627, above 828397. -/
theorem row_144627 : ordinaryPi (FullData.A.row (144627 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 828397) := ⟨Elkies28.K28Z018.datum475.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144627 : Fin 149155) 828397
    Elkies28.K28Z018.datum475.translatedRoot Elkies28.K28Z018.datum476.translatedRoot Elkies28.K28Z018.datum477.translatedRoot
    Elkies28.K28Z018.datum475.exponent Elkies28.K28Z018.datum476.exponent Elkies28.K28Z018.datum477.exponent
    Elkies28.K28Z018.datum475.root Elkies28.K28Z018.datum476.root Elkies28.K28Z018.datum477.root
    65892 65893 65894
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum475 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum475 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum475 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum476 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum476 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum476 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum477 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum477 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum477 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65894, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144627) =
      [(65892, 2), (65893, 2), (65894, 2)])

/-- Fully split scalar CSR row 144628, above 828407. -/
theorem row_144628 : ordinaryPi (FullData.A.row (144628 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 828407) := ⟨Elkies28.K28Z018.datum478.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144628 : Fin 149155) 828407
    Elkies28.K28Z018.datum478.translatedRoot Elkies28.K28Z018.datum479.translatedRoot Elkies28.K28Z018.datum480.translatedRoot
    Elkies28.K28Z018.datum478.exponent Elkies28.K28Z018.datum479.exponent Elkies28.K28Z018.datum480.exponent
    Elkies28.K28Z018.datum478.root Elkies28.K28Z018.datum479.root Elkies28.K28Z018.datum480.root
    65895 65896 65897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum478 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum478 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum478 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum479 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum479 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum479 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum480 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum480 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum480 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144628) =
      [(65895, 2), (65896, 2), (65897, 2)])

/-- Fully split scalar CSR row 144629, above 828431. -/
theorem row_144629 : ordinaryPi (FullData.A.row (144629 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 828431) := ⟨Elkies28.K28Z018.datum481.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144629 : Fin 149155) 828431
    Elkies28.K28Z018.datum481.translatedRoot Elkies28.K28Z018.datum482.translatedRoot Elkies28.K28Z018.datum483.translatedRoot
    Elkies28.K28Z018.datum481.exponent Elkies28.K28Z018.datum482.exponent Elkies28.K28Z018.datum483.exponent
    Elkies28.K28Z018.datum481.root Elkies28.K28Z018.datum482.root Elkies28.K28Z018.datum483.root
    65898 65899 65900
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum481 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum481 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum481 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum482 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum482 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum482 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum483 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum483 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum483 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65900, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144629) =
      [(65898, 2), (65899, 2), (65900, 2)])

/-- Fully split scalar CSR row 144630, above 828547. -/
theorem row_144630 : ordinaryPi (FullData.A.row (144630 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 828547) := ⟨Elkies28.K28Z018.datum486.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144630 : Fin 149155) 828547
    Elkies28.K28Z018.datum486.translatedRoot Elkies28.K28Z018.datum487.translatedRoot Elkies28.K28Z018.datum488.translatedRoot
    Elkies28.K28Z018.datum486.exponent Elkies28.K28Z018.datum487.exponent Elkies28.K28Z018.datum488.exponent
    Elkies28.K28Z018.datum486.root Elkies28.K28Z018.datum487.root Elkies28.K28Z018.datum488.root
    65903 65904 65905
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum486 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum486 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum486 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum487 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum487 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum487 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum488 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum488 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum488 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65905, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144630) =
      [(65903, 2), (65904, 2), (65905, 2)])

/-- Fully split scalar CSR row 144631, above 828757. -/
theorem row_144631 : ordinaryPi (FullData.A.row (144631 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 828757) := ⟨Elkies28.K28Z018.datum498.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144631 : Fin 149155) 828757
    Elkies28.K28Z018.datum498.translatedRoot Elkies28.K28Z018.datum499.translatedRoot Elkies28.K28Z018.datum500.translatedRoot
    Elkies28.K28Z018.datum498.exponent Elkies28.K28Z018.datum499.exponent Elkies28.K28Z018.datum500.exponent
    Elkies28.K28Z018.datum498.root Elkies28.K28Z018.datum499.root Elkies28.K28Z018.datum500.root
    65915 65916 65917
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum498 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum498 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum498 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum499 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum499 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum499 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum500 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum500 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum500 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65917, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144631) =
      [(65915, 2), (65916, 2), (65917, 2)])

/-- Fully split scalar CSR row 144632, above 828823. -/
theorem row_144632 : ordinaryPi (FullData.A.row (144632 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 828823) := ⟨Elkies28.K28Z018.datum505.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144632 : Fin 149155) 828823
    Elkies28.K28Z018.datum505.translatedRoot Elkies28.K28Z018.datum506.translatedRoot Elkies28.K28Z018.datum507.translatedRoot
    Elkies28.K28Z018.datum505.exponent Elkies28.K28Z018.datum506.exponent Elkies28.K28Z018.datum507.exponent
    Elkies28.K28Z018.datum505.root Elkies28.K28Z018.datum506.root Elkies28.K28Z018.datum507.root
    65922 65923 65924
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum505 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum505 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum505 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum506 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum506 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum506 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum507 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum507 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum507 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65924, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144632) =
      [(65922, 2), (65923, 2), (65924, 2)])

/-- Fully split scalar CSR row 144633, above 829069. -/
theorem row_144633 : ordinaryPi (FullData.A.row (144633 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 829069) := ⟨Elkies28.K28Z018.datum516.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144633 : Fin 149155) 829069
    Elkies28.K28Z018.datum516.translatedRoot Elkies28.K28Z018.datum517.translatedRoot Elkies28.K28Z018.datum518.translatedRoot
    Elkies28.K28Z018.datum516.exponent Elkies28.K28Z018.datum517.exponent Elkies28.K28Z018.datum518.exponent
    Elkies28.K28Z018.datum516.root Elkies28.K28Z018.datum517.root Elkies28.K28Z018.datum518.root
    65933 65934 65935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum516 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum516 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum516 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum517 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum517 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum517 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum518 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum518 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum518 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144633) =
      [(65933, 2), (65934, 2), (65935, 2)])

/-- Fully split scalar CSR row 144634, above 829093. -/
theorem row_144634 : ordinaryPi (FullData.A.row (144634 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 829093) := ⟨Elkies28.K28Z018.datum519.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144634 : Fin 149155) 829093
    Elkies28.K28Z018.datum519.translatedRoot Elkies28.K28Z018.datum520.translatedRoot Elkies28.K28Z018.datum521.translatedRoot
    Elkies28.K28Z018.datum519.exponent Elkies28.K28Z018.datum520.exponent Elkies28.K28Z018.datum521.exponent
    Elkies28.K28Z018.datum519.root Elkies28.K28Z018.datum520.root Elkies28.K28Z018.datum521.root
    65936 65937 65938
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum519 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum519 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum519 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum520 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum520 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum520 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum521 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum521 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum521 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65938, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144634) =
      [(65936, 2), (65937, 2), (65938, 2)])

/-- Fully split scalar CSR row 144635, above 829223. -/
theorem row_144635 : ordinaryPi (FullData.A.row (144635 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 829223) := ⟨Elkies28.K28Z018.datum526.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144635 : Fin 149155) 829223
    Elkies28.K28Z018.datum526.translatedRoot Elkies28.K28Z018.datum527.translatedRoot Elkies28.K28Z018.datum528.translatedRoot
    Elkies28.K28Z018.datum526.exponent Elkies28.K28Z018.datum527.exponent Elkies28.K28Z018.datum528.exponent
    Elkies28.K28Z018.datum526.root Elkies28.K28Z018.datum527.root Elkies28.K28Z018.datum528.root
    65943 65944 65945
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum526 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum526 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum526 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum527 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum527 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum527 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum528 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum528 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum528 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65945, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144635) =
      [(65943, 2), (65944, 2), (65945, 2)])

/-- Fully split scalar CSR row 144636, above 829249. -/
theorem row_144636 : ordinaryPi (FullData.A.row (144636 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 829249) := ⟨Elkies28.K28Z018.datum529.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144636 : Fin 149155) 829249
    Elkies28.K28Z018.datum529.translatedRoot Elkies28.K28Z018.datum530.translatedRoot Elkies28.K28Z018.datum531.translatedRoot
    Elkies28.K28Z018.datum529.exponent Elkies28.K28Z018.datum530.exponent Elkies28.K28Z018.datum531.exponent
    Elkies28.K28Z018.datum529.root Elkies28.K28Z018.datum530.root Elkies28.K28Z018.datum531.root
    65946 65947 65948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum529 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum529 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum529 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum530 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum530 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum530 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum531 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum531 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum531 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144636) =
      [(65946, 2), (65947, 2), (65948, 2)])

/-- Fully split scalar CSR row 144637, above 829267. -/
theorem row_144637 : ordinaryPi (FullData.A.row (144637 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 829267) := ⟨Elkies28.K28Z018.datum532.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144637 : Fin 149155) 829267
    Elkies28.K28Z018.datum532.translatedRoot Elkies28.K28Z018.datum533.translatedRoot Elkies28.K28Z018.datum534.translatedRoot
    Elkies28.K28Z018.datum532.exponent Elkies28.K28Z018.datum533.exponent Elkies28.K28Z018.datum534.exponent
    Elkies28.K28Z018.datum532.root Elkies28.K28Z018.datum533.root Elkies28.K28Z018.datum534.root
    65949 65950 65951
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum532 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum532 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum532 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum533 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum533 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum533 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum534 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum534 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum534 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65951, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144637) =
      [(65949, 2), (65950, 2), (65951, 2)])

/-- Fully split scalar CSR row 144638, above 829319. -/
theorem row_144638 : ordinaryPi (FullData.A.row (144638 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 829319) := ⟨Elkies28.K28Z018.datum537.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144638 : Fin 149155) 829319
    Elkies28.K28Z018.datum537.translatedRoot Elkies28.K28Z018.datum538.translatedRoot Elkies28.K28Z018.datum539.translatedRoot
    Elkies28.K28Z018.datum537.exponent Elkies28.K28Z018.datum538.exponent Elkies28.K28Z018.datum539.exponent
    Elkies28.K28Z018.datum537.root Elkies28.K28Z018.datum538.root Elkies28.K28Z018.datum539.root
    65954 65955 65956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum537 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum537 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum537 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum538 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum538 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum538 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum539 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum539 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum539 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144638) =
      [(65954, 2), (65955, 2), (65956, 2)])

/-- Fully split scalar CSR row 144639, above 829501. -/
theorem row_144639 : ordinaryPi (FullData.A.row (144639 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 829501) := ⟨Elkies28.K28Z018.datum544.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144639 : Fin 149155) 829501
    Elkies28.K28Z018.datum544.translatedRoot Elkies28.K28Z018.datum545.translatedRoot Elkies28.K28Z018.datum546.translatedRoot
    Elkies28.K28Z018.datum544.exponent Elkies28.K28Z018.datum545.exponent Elkies28.K28Z018.datum546.exponent
    Elkies28.K28Z018.datum544.root Elkies28.K28Z018.datum545.root Elkies28.K28Z018.datum546.root
    65961 65962 65963
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum544 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum544 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum544 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum545 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum545 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum545 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum546 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum546 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum546 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65963, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144639) =
      [(65961, 2), (65962, 2), (65963, 2)])

/-- Fully split scalar CSR row 144640, above 829601. -/
theorem row_144640 : ordinaryPi (FullData.A.row (144640 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 829601) := ⟨Elkies28.K28Z018.datum551.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144640 : Fin 149155) 829601
    Elkies28.K28Z018.datum551.translatedRoot Elkies28.K28Z018.datum552.translatedRoot Elkies28.K28Z018.datum553.translatedRoot
    Elkies28.K28Z018.datum551.exponent Elkies28.K28Z018.datum552.exponent Elkies28.K28Z018.datum553.exponent
    Elkies28.K28Z018.datum551.root Elkies28.K28Z018.datum552.root Elkies28.K28Z018.datum553.root
    65968 65969 65970
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum551 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum551 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum551 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum552 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum552 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum552 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum553 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum553 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum553 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65970, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144640) =
      [(65968, 2), (65969, 2), (65970, 2)])

/-- Fully split scalar CSR row 144641, above 829847. -/
theorem row_144641 : ordinaryPi (FullData.A.row (144641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 829847) := ⟨Elkies28.K28Z018.datum565.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144641 : Fin 149155) 829847
    Elkies28.K28Z018.datum565.translatedRoot Elkies28.K28Z018.datum566.translatedRoot Elkies28.K28Z018.datum567.translatedRoot
    Elkies28.K28Z018.datum565.exponent Elkies28.K28Z018.datum566.exponent Elkies28.K28Z018.datum567.exponent
    Elkies28.K28Z018.datum565.root Elkies28.K28Z018.datum566.root Elkies28.K28Z018.datum567.root
    65982 65983 65984
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum565 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum565 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum565 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum566 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum566 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum566 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum567 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum567 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum567 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65984, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144641) =
      [(65982, 2), (65983, 2), (65984, 2)])

/-- Fully split scalar CSR row 144642, above 829849. -/
theorem row_144642 : ordinaryPi (FullData.A.row (144642 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 829849) := ⟨Elkies28.K28Z018.datum568.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144642 : Fin 149155) 829849
    Elkies28.K28Z018.datum568.translatedRoot Elkies28.K28Z018.datum569.translatedRoot Elkies28.K28Z018.datum570.translatedRoot
    Elkies28.K28Z018.datum568.exponent Elkies28.K28Z018.datum569.exponent Elkies28.K28Z018.datum570.exponent
    Elkies28.K28Z018.datum568.root Elkies28.K28Z018.datum569.root Elkies28.K28Z018.datum570.root
    65985 65986 65987
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum568 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum568 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum568 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum569 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum569 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum569 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum570 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum570 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum570 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65987, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144642) =
      [(65985, 2), (65986, 2), (65987, 2)])

/-- Fully split scalar CSR row 144643, above 829883. -/
theorem row_144643 : ordinaryPi (FullData.A.row (144643 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 829883) := ⟨Elkies28.K28Z018.datum571.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144643 : Fin 149155) 829883
    Elkies28.K28Z018.datum571.translatedRoot Elkies28.K28Z018.datum572.translatedRoot Elkies28.K28Z018.datum573.translatedRoot
    Elkies28.K28Z018.datum571.exponent Elkies28.K28Z018.datum572.exponent Elkies28.K28Z018.datum573.exponent
    Elkies28.K28Z018.datum571.root Elkies28.K28Z018.datum572.root Elkies28.K28Z018.datum573.root
    65988 65989 65990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum571 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum571 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum571 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum572 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum572 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum572 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum573 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum573 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum573 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144643) =
      [(65988, 2), (65989, 2), (65990, 2)])

/-- Fully split scalar CSR row 144644, above 829987. -/
theorem row_144644 : ordinaryPi (FullData.A.row (144644 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 829987) := ⟨Elkies28.K28Z018.datum576.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144644 : Fin 149155) 829987
    Elkies28.K28Z018.datum576.translatedRoot Elkies28.K28Z018.datum577.translatedRoot Elkies28.K28Z018.datum578.translatedRoot
    Elkies28.K28Z018.datum576.exponent Elkies28.K28Z018.datum577.exponent Elkies28.K28Z018.datum578.exponent
    Elkies28.K28Z018.datum576.root Elkies28.K28Z018.datum577.root Elkies28.K28Z018.datum578.root
    65993 65994 65995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum576 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum576 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum576 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum577 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum577 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum577 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum578 ∈ Elkies28.K28C329.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum578 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum578 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨65995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144644) =
      [(65993, 2), (65994, 2), (65995, 2)])

/-- Fully split scalar CSR row 144645, above 830143. -/
theorem row_144645 : ordinaryPi (FullData.A.row (144645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 830143) := ⟨Elkies28.K28Z018.datum586.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144645 : Fin 149155) 830143
    Elkies28.K28Z018.datum586.translatedRoot Elkies28.K28Z018.datum587.translatedRoot Elkies28.K28Z018.datum588.translatedRoot
    Elkies28.K28Z018.datum586.exponent Elkies28.K28Z018.datum587.exponent Elkies28.K28Z018.datum588.exponent
    Elkies28.K28Z018.datum586.root Elkies28.K28Z018.datum587.root Elkies28.K28Z018.datum588.root
    66003 66004 66005
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum586 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum586 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum586 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum587 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum587 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum587 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum588 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum588 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum588 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66005, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144645) =
      [(66003, 2), (66004, 2), (66005, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
