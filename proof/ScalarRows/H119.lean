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
/-- Fully split scalar CSR row 145546, above 902053. -/
theorem row_145546 : ordinaryPi (FullData.A.row (145546 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902053) := ⟨Elkies28.K28Z023.datum884.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145546 : Fin 149155) 902053
    Elkies28.K28Z023.datum884.translatedRoot Elkies28.K28Z023.datum885.translatedRoot Elkies28.K28Z023.datum886.translatedRoot
    Elkies28.K28Z023.datum884.exponent Elkies28.K28Z023.datum885.exponent Elkies28.K28Z023.datum886.exponent
    Elkies28.K28Z023.datum884.root Elkies28.K28Z023.datum885.root Elkies28.K28Z023.datum886.root
    71301 71302 71303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum884 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum884 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum884 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum885 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum885 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum885 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum886 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum886 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum886 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145546) =
      [(71301, 2), (71302, 2), (71303, 2)])

/-- Fully split scalar CSR row 145547, above 902191. -/
theorem row_145547 : ordinaryPi (FullData.A.row (145547 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902191) := ⟨Elkies28.K28Z023.datum892.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145547 : Fin 149155) 902191
    Elkies28.K28Z023.datum892.translatedRoot Elkies28.K28Z023.datum893.translatedRoot Elkies28.K28Z023.datum894.translatedRoot
    Elkies28.K28Z023.datum892.exponent Elkies28.K28Z023.datum893.exponent Elkies28.K28Z023.datum894.exponent
    Elkies28.K28Z023.datum892.root Elkies28.K28Z023.datum893.root Elkies28.K28Z023.datum894.root
    71309 71310 71311
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum892 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum892 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum892 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum893 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum893 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum893 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum894 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum894 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum894 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71311, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145547) =
      [(71309, 2), (71310, 2), (71311, 2)])

/-- Fully split scalar CSR row 145548, above 902227. -/
theorem row_145548 : ordinaryPi (FullData.A.row (145548 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902227) := ⟨Elkies28.K28Z023.datum896.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145548 : Fin 149155) 902227
    Elkies28.K28Z023.datum896.translatedRoot Elkies28.K28Z023.datum897.translatedRoot Elkies28.K28Z023.datum898.translatedRoot
    Elkies28.K28Z023.datum896.exponent Elkies28.K28Z023.datum897.exponent Elkies28.K28Z023.datum898.exponent
    Elkies28.K28Z023.datum896.root Elkies28.K28Z023.datum897.root Elkies28.K28Z023.datum898.root
    71313 71314 71315
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum896 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum896 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum896 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum897 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum897 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum897 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum898 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum898 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum898 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71315, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145548) =
      [(71313, 2), (71314, 2), (71315, 2)])

/-- Fully split scalar CSR row 145549, above 902333. -/
theorem row_145549 : ordinaryPi (FullData.A.row (145549 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902333) := ⟨Elkies28.K28Z023.datum904.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145549 : Fin 149155) 902333
    Elkies28.K28Z023.datum904.translatedRoot Elkies28.K28Z023.datum905.translatedRoot Elkies28.K28Z023.datum906.translatedRoot
    Elkies28.K28Z023.datum904.exponent Elkies28.K28Z023.datum905.exponent Elkies28.K28Z023.datum906.exponent
    Elkies28.K28Z023.datum904.root Elkies28.K28Z023.datum905.root Elkies28.K28Z023.datum906.root
    71321 71322 71323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum904 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum904 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum904 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum905 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum905 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum905 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum906 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum906 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum906 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145549) =
      [(71321, 2), (71322, 2), (71323, 2)])

/-- Fully split scalar CSR row 145550, above 902413. -/
theorem row_145550 : ordinaryPi (FullData.A.row (145550 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902413) := ⟨Elkies28.K28Z023.datum909.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145550 : Fin 149155) 902413
    Elkies28.K28Z023.datum909.translatedRoot Elkies28.K28Z023.datum910.translatedRoot Elkies28.K28Z023.datum911.translatedRoot
    Elkies28.K28Z023.datum909.exponent Elkies28.K28Z023.datum910.exponent Elkies28.K28Z023.datum911.exponent
    Elkies28.K28Z023.datum909.root Elkies28.K28Z023.datum910.root Elkies28.K28Z023.datum911.root
    71326 71327 71328
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum909 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum909 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum909 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum910 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum910 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum910 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum911 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum911 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum911 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71328, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145550) =
      [(71326, 2), (71327, 2), (71328, 2)])

/-- Fully split scalar CSR row 145551, above 902501. -/
theorem row_145551 : ordinaryPi (FullData.A.row (145551 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902501) := ⟨Elkies28.K28Z023.datum913.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145551 : Fin 149155) 902501
    Elkies28.K28Z023.datum913.translatedRoot Elkies28.K28Z023.datum914.translatedRoot Elkies28.K28Z023.datum915.translatedRoot
    Elkies28.K28Z023.datum913.exponent Elkies28.K28Z023.datum914.exponent Elkies28.K28Z023.datum915.exponent
    Elkies28.K28Z023.datum913.root Elkies28.K28Z023.datum914.root Elkies28.K28Z023.datum915.root
    71330 71331 71332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum913 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum913 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum913 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum914 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum914 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum914 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum915 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum915 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum915 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145551) =
      [(71330, 2), (71331, 2), (71332, 2)])

/-- Fully split scalar CSR row 145552, above 902521. -/
theorem row_145552 : ordinaryPi (FullData.A.row (145552 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902521) := ⟨Elkies28.K28Z023.datum917.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145552 : Fin 149155) 902521
    Elkies28.K28Z023.datum917.translatedRoot Elkies28.K28Z023.datum918.translatedRoot Elkies28.K28Z023.datum919.translatedRoot
    Elkies28.K28Z023.datum917.exponent Elkies28.K28Z023.datum918.exponent Elkies28.K28Z023.datum919.exponent
    Elkies28.K28Z023.datum917.root Elkies28.K28Z023.datum918.root Elkies28.K28Z023.datum919.root
    71334 71335 71336
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum917 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum917 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum917 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum918 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum918 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum918 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum919 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum919 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum919 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71336, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145552) =
      [(71334, 2), (71335, 2), (71336, 2)])

/-- Fully split scalar CSR row 145553, above 902579. -/
theorem row_145553 : ordinaryPi (FullData.A.row (145553 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902579) := ⟨Elkies28.K28Z023.datum921.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145553 : Fin 149155) 902579
    Elkies28.K28Z023.datum921.translatedRoot Elkies28.K28Z023.datum922.translatedRoot Elkies28.K28Z023.datum923.translatedRoot
    Elkies28.K28Z023.datum921.exponent Elkies28.K28Z023.datum922.exponent Elkies28.K28Z023.datum923.exponent
    Elkies28.K28Z023.datum921.root Elkies28.K28Z023.datum922.root Elkies28.K28Z023.datum923.root
    71338 71339 71340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum921 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum921 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum921 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum922 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum922 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum922 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum923 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum923 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum923 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145553) =
      [(71338, 2), (71339, 2), (71340, 2)])

/-- Fully split scalar CSR row 145554, above 902599. -/
theorem row_145554 : ordinaryPi (FullData.A.row (145554 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902599) := ⟨Elkies28.K28Z023.datum925.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145554 : Fin 149155) 902599
    Elkies28.K28Z023.datum925.translatedRoot Elkies28.K28Z023.datum926.translatedRoot Elkies28.K28Z023.datum927.translatedRoot
    Elkies28.K28Z023.datum925.exponent Elkies28.K28Z023.datum926.exponent Elkies28.K28Z023.datum927.exponent
    Elkies28.K28Z023.datum925.root Elkies28.K28Z023.datum926.root Elkies28.K28Z023.datum927.root
    71342 71343 71344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum925 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum925 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum925 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum926 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum926 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum926 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum927 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum927 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum927 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145554) =
      [(71342, 2), (71343, 2), (71344, 2)])

/-- Fully split scalar CSR row 145555, above 902669. -/
theorem row_145555 : ordinaryPi (FullData.A.row (145555 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902669) := ⟨Elkies28.K28Z023.datum929.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145555 : Fin 149155) 902669
    Elkies28.K28Z023.datum929.translatedRoot Elkies28.K28Z023.datum930.translatedRoot Elkies28.K28Z023.datum931.translatedRoot
    Elkies28.K28Z023.datum929.exponent Elkies28.K28Z023.datum930.exponent Elkies28.K28Z023.datum931.exponent
    Elkies28.K28Z023.datum929.root Elkies28.K28Z023.datum930.root Elkies28.K28Z023.datum931.root
    71346 71347 71348
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum929 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum929 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum929 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum930 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum930 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum930 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum931 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum931 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum931 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71348, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145555) =
      [(71346, 2), (71347, 2), (71348, 2)])

/-- Fully split scalar CSR row 145556, above 902677. -/
theorem row_145556 : ordinaryPi (FullData.A.row (145556 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902677) := ⟨Elkies28.K28Z023.datum932.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145556 : Fin 149155) 902677
    Elkies28.K28Z023.datum932.translatedRoot Elkies28.K28Z023.datum933.translatedRoot Elkies28.K28Z023.datum934.translatedRoot
    Elkies28.K28Z023.datum932.exponent Elkies28.K28Z023.datum933.exponent Elkies28.K28Z023.datum934.exponent
    Elkies28.K28Z023.datum932.root Elkies28.K28Z023.datum933.root Elkies28.K28Z023.datum934.root
    71349 71350 71351
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum932 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum932 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum932 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum933 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum933 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum933 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum934 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum934 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum934 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71351, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145556) =
      [(71349, 2), (71350, 2), (71351, 2)])

/-- Fully split scalar CSR row 145557, above 902753. -/
theorem row_145557 : ordinaryPi (FullData.A.row (145557 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902753) := ⟨Elkies28.K28Z023.datum937.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145557 : Fin 149155) 902753
    Elkies28.K28Z023.datum937.translatedRoot Elkies28.K28Z023.datum938.translatedRoot Elkies28.K28Z023.datum939.translatedRoot
    Elkies28.K28Z023.datum937.exponent Elkies28.K28Z023.datum938.exponent Elkies28.K28Z023.datum939.exponent
    Elkies28.K28Z023.datum937.root Elkies28.K28Z023.datum938.root Elkies28.K28Z023.datum939.root
    71354 71355 71356
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum937 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum937 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum937 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum938 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum938 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum938 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum939 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum939 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum939 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71356, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145557) =
      [(71354, 2), (71355, 2), (71356, 2)])

/-- Fully split scalar CSR row 145558, above 902767. -/
theorem row_145558 : ordinaryPi (FullData.A.row (145558 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902767) := ⟨Elkies28.K28Z023.datum940.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145558 : Fin 149155) 902767
    Elkies28.K28Z023.datum940.translatedRoot Elkies28.K28Z023.datum941.translatedRoot Elkies28.K28Z023.datum942.translatedRoot
    Elkies28.K28Z023.datum940.exponent Elkies28.K28Z023.datum941.exponent Elkies28.K28Z023.datum942.exponent
    Elkies28.K28Z023.datum940.root Elkies28.K28Z023.datum941.root Elkies28.K28Z023.datum942.root
    71357 71358 71359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum940 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum940 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum940 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum941 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum941 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum941 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum942 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum942 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum942 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145558) =
      [(71357, 2), (71358, 2), (71359, 2)])

/-- Fully split scalar CSR row 145559, above 902771. -/
theorem row_145559 : ordinaryPi (FullData.A.row (145559 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902771) := ⟨Elkies28.K28Z023.datum943.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145559 : Fin 149155) 902771
    Elkies28.K28Z023.datum943.translatedRoot Elkies28.K28Z023.datum944.translatedRoot Elkies28.K28Z023.datum945.translatedRoot
    Elkies28.K28Z023.datum943.exponent Elkies28.K28Z023.datum944.exponent Elkies28.K28Z023.datum945.exponent
    Elkies28.K28Z023.datum943.root Elkies28.K28Z023.datum944.root Elkies28.K28Z023.datum945.root
    71360 71361 71362
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum943 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum943 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum943 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum944 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum944 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum944 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum945 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum945 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum945 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71362, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145559) =
      [(71360, 2), (71361, 2), (71362, 2)])

/-- Fully split scalar CSR row 145560, above 902903. -/
theorem row_145560 : ordinaryPi (FullData.A.row (145560 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902903) := ⟨Elkies28.K28Z023.datum951.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145560 : Fin 149155) 902903
    Elkies28.K28Z023.datum951.translatedRoot Elkies28.K28Z023.datum952.translatedRoot Elkies28.K28Z023.datum953.translatedRoot
    Elkies28.K28Z023.datum951.exponent Elkies28.K28Z023.datum952.exponent Elkies28.K28Z023.datum953.exponent
    Elkies28.K28Z023.datum951.root Elkies28.K28Z023.datum952.root Elkies28.K28Z023.datum953.root
    71368 71369 71370
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum951 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum951 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum951 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum952 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum952 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum952 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum953 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum953 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum953 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71370, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145560) =
      [(71368, 2), (71369, 2), (71370, 2)])

/-- Fully split scalar CSR row 145561, above 902977. -/
theorem row_145561 : ordinaryPi (FullData.A.row (145561 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 902977) := ⟨Elkies28.K28Z023.datum955.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145561 : Fin 149155) 902977
    Elkies28.K28Z023.datum955.translatedRoot Elkies28.K28Z023.datum956.translatedRoot Elkies28.K28Z023.datum957.translatedRoot
    Elkies28.K28Z023.datum955.exponent Elkies28.K28Z023.datum956.exponent Elkies28.K28Z023.datum957.exponent
    Elkies28.K28Z023.datum955.root Elkies28.K28Z023.datum956.root Elkies28.K28Z023.datum957.root
    71372 71373 71374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum955 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum955 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum955 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum956 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum956 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum956 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum957 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum957 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum957 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145561) =
      [(71372, 2), (71373, 2), (71374, 2)])

/-- Fully split scalar CSR row 145562, above 903037. -/
theorem row_145562 : ordinaryPi (FullData.A.row (145562 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 903037) := ⟨Elkies28.K28Z023.datum962.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145562 : Fin 149155) 903037
    Elkies28.K28Z023.datum962.translatedRoot Elkies28.K28Z023.datum963.translatedRoot Elkies28.K28Z023.datum964.translatedRoot
    Elkies28.K28Z023.datum962.exponent Elkies28.K28Z023.datum963.exponent Elkies28.K28Z023.datum964.exponent
    Elkies28.K28Z023.datum962.root Elkies28.K28Z023.datum963.root Elkies28.K28Z023.datum964.root
    71379 71380 71381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum962 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum962 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum962 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum963 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum963 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum963 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum964 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum964 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum964 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145562) =
      [(71379, 2), (71380, 2), (71381, 2)])

/-- Fully split scalar CSR row 145563, above 903079. -/
theorem row_145563 : ordinaryPi (FullData.A.row (145563 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 903079) := ⟨Elkies28.K28Z023.datum965.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145563 : Fin 149155) 903079
    Elkies28.K28Z023.datum965.translatedRoot Elkies28.K28Z023.datum966.translatedRoot Elkies28.K28Z023.datum967.translatedRoot
    Elkies28.K28Z023.datum965.exponent Elkies28.K28Z023.datum966.exponent Elkies28.K28Z023.datum967.exponent
    Elkies28.K28Z023.datum965.root Elkies28.K28Z023.datum966.root Elkies28.K28Z023.datum967.root
    71382 71383 71384
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum965 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum965 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum965 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum966 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum966 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum966 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum967 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum967 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum967 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71384, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145563) =
      [(71382, 2), (71383, 2), (71384, 2)])

/-- Fully split scalar CSR row 145564, above 903163. -/
theorem row_145564 : ordinaryPi (FullData.A.row (145564 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 903163) := ⟨Elkies28.K28Z023.datum969.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145564 : Fin 149155) 903163
    Elkies28.K28Z023.datum969.translatedRoot Elkies28.K28Z023.datum970.translatedRoot Elkies28.K28Z023.datum971.translatedRoot
    Elkies28.K28Z023.datum969.exponent Elkies28.K28Z023.datum970.exponent Elkies28.K28Z023.datum971.exponent
    Elkies28.K28Z023.datum969.root Elkies28.K28Z023.datum970.root Elkies28.K28Z023.datum971.root
    71386 71387 71388
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum969 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum969 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum969 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum970 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum970 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum970 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum971 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum971 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum971 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71388, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145564) =
      [(71386, 2), (71387, 2), (71388, 2)])

/-- Fully split scalar CSR row 145565, above 903389. -/
theorem row_145565 : ordinaryPi (FullData.A.row (145565 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 903389) := ⟨Elkies28.K28Z023.datum981.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145565 : Fin 149155) 903389
    Elkies28.K28Z023.datum981.translatedRoot Elkies28.K28Z023.datum982.translatedRoot Elkies28.K28Z023.datum983.translatedRoot
    Elkies28.K28Z023.datum981.exponent Elkies28.K28Z023.datum982.exponent Elkies28.K28Z023.datum983.exponent
    Elkies28.K28Z023.datum981.root Elkies28.K28Z023.datum982.root Elkies28.K28Z023.datum983.root
    71398 71399 71400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum981 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum981 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum981 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum982 ∈ Elkies28.K28C356.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum982 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum982 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum983 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum983 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum983 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145565) =
      [(71398, 2), (71399, 2), (71400, 2)])

/-- Fully split scalar CSR row 145566, above 903407. -/
theorem row_145566 : ordinaryPi (FullData.A.row (145566 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 903407) := ⟨Elkies28.K28Z023.datum986.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145566 : Fin 149155) 903407
    Elkies28.K28Z023.datum986.translatedRoot Elkies28.K28Z023.datum987.translatedRoot Elkies28.K28Z023.datum988.translatedRoot
    Elkies28.K28Z023.datum986.exponent Elkies28.K28Z023.datum987.exponent Elkies28.K28Z023.datum988.exponent
    Elkies28.K28Z023.datum986.root Elkies28.K28Z023.datum987.root Elkies28.K28Z023.datum988.root
    71403 71404 71405
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum986 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum986 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum986 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum987 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum987 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum987 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum988 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum988 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum988 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71405, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145566) =
      [(71403, 2), (71404, 2), (71405, 2)])

/-- Fully split scalar CSR row 145567, above 903421. -/
theorem row_145567 : ordinaryPi (FullData.A.row (145567 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 903421) := ⟨Elkies28.K28Z023.datum989.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145567 : Fin 149155) 903421
    Elkies28.K28Z023.datum989.translatedRoot Elkies28.K28Z023.datum990.translatedRoot Elkies28.K28Z023.datum991.translatedRoot
    Elkies28.K28Z023.datum989.exponent Elkies28.K28Z023.datum990.exponent Elkies28.K28Z023.datum991.exponent
    Elkies28.K28Z023.datum989.root Elkies28.K28Z023.datum990.root Elkies28.K28Z023.datum991.root
    71406 71407 71408
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum989 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum989 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum989 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum990 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum990 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum990 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum991 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum991 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum991 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71408, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145567) =
      [(71406, 2), (71407, 2), (71408, 2)])

/-- Fully split scalar CSR row 145568, above 903803. -/
theorem row_145568 : ordinaryPi (FullData.A.row (145568 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 903803) := ⟨Elkies28.K28Z024.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145568 : Fin 149155) 903803
    Elkies28.K28Z024.datum011.translatedRoot Elkies28.K28Z024.datum012.translatedRoot Elkies28.K28Z024.datum013.translatedRoot
    Elkies28.K28Z024.datum011.exponent Elkies28.K28Z024.datum012.exponent Elkies28.K28Z024.datum013.exponent
    Elkies28.K28Z024.datum011.root Elkies28.K28Z024.datum012.root Elkies28.K28Z024.datum013.root
    71428 71429 71430
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum011 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum011 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum011 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum012 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum012 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum012 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum013 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum013 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum013 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71430, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145568) =
      [(71428, 2), (71429, 2), (71430, 2)])

/-- Fully split scalar CSR row 145569, above 903883. -/
theorem row_145569 : ordinaryPi (FullData.A.row (145569 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 903883) := ⟨Elkies28.K28Z024.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145569 : Fin 149155) 903883
    Elkies28.K28Z024.datum015.translatedRoot Elkies28.K28Z024.datum016.translatedRoot Elkies28.K28Z024.datum017.translatedRoot
    Elkies28.K28Z024.datum015.exponent Elkies28.K28Z024.datum016.exponent Elkies28.K28Z024.datum017.exponent
    Elkies28.K28Z024.datum015.root Elkies28.K28Z024.datum016.root Elkies28.K28Z024.datum017.root
    71432 71433 71434
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum015 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum015 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum015 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum016 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum016 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum016 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum017 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum017 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum017 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71434, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145569) =
      [(71432, 2), (71433, 2), (71434, 2)])

/-- Fully split scalar CSR row 145570, above 904097. -/
theorem row_145570 : ordinaryPi (FullData.A.row (145570 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 904097) := ⟨Elkies28.K28Z024.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145570 : Fin 149155) 904097
    Elkies28.K28Z024.datum030.translatedRoot Elkies28.K28Z024.datum031.translatedRoot Elkies28.K28Z024.datum032.translatedRoot
    Elkies28.K28Z024.datum030.exponent Elkies28.K28Z024.datum031.exponent Elkies28.K28Z024.datum032.exponent
    Elkies28.K28Z024.datum030.root Elkies28.K28Z024.datum031.root Elkies28.K28Z024.datum032.root
    71447 71448 71449
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum030 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum030 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum030 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum031 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum031 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum031 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum032 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum032 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum032 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71449, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145570) =
      [(71447, 2), (71448, 2), (71449, 2)])

/-- Fully split scalar CSR row 145571, above 904117. -/
theorem row_145571 : ordinaryPi (FullData.A.row (145571 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 904117) := ⟨Elkies28.K28Z024.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145571 : Fin 149155) 904117
    Elkies28.K28Z024.datum033.translatedRoot Elkies28.K28Z024.datum034.translatedRoot Elkies28.K28Z024.datum035.translatedRoot
    Elkies28.K28Z024.datum033.exponent Elkies28.K28Z024.datum034.exponent Elkies28.K28Z024.datum035.exponent
    Elkies28.K28Z024.datum033.root Elkies28.K28Z024.datum034.root Elkies28.K28Z024.datum035.root
    71450 71451 71452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum033 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum033 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum033 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum034 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum034 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum034 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum035 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum035 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum035 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145571) =
      [(71450, 2), (71451, 2), (71452, 2)])

/-- Fully split scalar CSR row 145572, above 904121. -/
theorem row_145572 : ordinaryPi (FullData.A.row (145572 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 904121) := ⟨Elkies28.K28Z024.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145572 : Fin 149155) 904121
    Elkies28.K28Z024.datum036.translatedRoot Elkies28.K28Z024.datum037.translatedRoot Elkies28.K28Z024.datum038.translatedRoot
    Elkies28.K28Z024.datum036.exponent Elkies28.K28Z024.datum037.exponent Elkies28.K28Z024.datum038.exponent
    Elkies28.K28Z024.datum036.root Elkies28.K28Z024.datum037.root Elkies28.K28Z024.datum038.root
    71453 71454 71455
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum036 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum036 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum036 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum037 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum037 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum037 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum038 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum038 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum038 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71455, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145572) =
      [(71453, 2), (71454, 2), (71455, 2)])

/-- Fully split scalar CSR row 145573, above 904207. -/
theorem row_145573 : ordinaryPi (FullData.A.row (145573 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 904207) := ⟨Elkies28.K28Z024.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145573 : Fin 149155) 904207
    Elkies28.K28Z024.datum042.translatedRoot Elkies28.K28Z024.datum043.translatedRoot Elkies28.K28Z024.datum044.translatedRoot
    Elkies28.K28Z024.datum042.exponent Elkies28.K28Z024.datum043.exponent Elkies28.K28Z024.datum044.exponent
    Elkies28.K28Z024.datum042.root Elkies28.K28Z024.datum043.root Elkies28.K28Z024.datum044.root
    71459 71460 71461
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum042 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum042 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum042 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum043 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum043 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum043 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum044 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum044 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum044 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71461, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145573) =
      [(71459, 2), (71460, 2), (71461, 2)])

/-- Fully split scalar CSR row 145574, above 904361. -/
theorem row_145574 : ordinaryPi (FullData.A.row (145574 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 904361) := ⟨Elkies28.K28Z024.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145574 : Fin 149155) 904361
    Elkies28.K28Z024.datum048.translatedRoot Elkies28.K28Z024.datum049.translatedRoot Elkies28.K28Z024.datum050.translatedRoot
    Elkies28.K28Z024.datum048.exponent Elkies28.K28Z024.datum049.exponent Elkies28.K28Z024.datum050.exponent
    Elkies28.K28Z024.datum048.root Elkies28.K28Z024.datum049.root Elkies28.K28Z024.datum050.root
    71465 71466 71467
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum048 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum048 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum048 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum049 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum049 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum049 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum050 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum050 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum050 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71467, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145574) =
      [(71465, 2), (71466, 2), (71467, 2)])

/-- Fully split scalar CSR row 145575, above 904627. -/
theorem row_145575 : ordinaryPi (FullData.A.row (145575 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 904627) := ⟨Elkies28.K28Z024.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145575 : Fin 149155) 904627
    Elkies28.K28Z024.datum064.translatedRoot Elkies28.K28Z024.datum065.translatedRoot Elkies28.K28Z024.datum066.translatedRoot
    Elkies28.K28Z024.datum064.exponent Elkies28.K28Z024.datum065.exponent Elkies28.K28Z024.datum066.exponent
    Elkies28.K28Z024.datum064.root Elkies28.K28Z024.datum065.root Elkies28.K28Z024.datum066.root
    71481 71482 71483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum064 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum064 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum064 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum065 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum065 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum065 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum066 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum066 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum066 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145575) =
      [(71481, 2), (71482, 2), (71483, 2)])

/-- Fully split scalar CSR row 145576, above 904667. -/
theorem row_145576 : ordinaryPi (FullData.A.row (145576 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 904667) := ⟨Elkies28.K28Z024.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145576 : Fin 149155) 904667
    Elkies28.K28Z024.datum070.translatedRoot Elkies28.K28Z024.datum071.translatedRoot Elkies28.K28Z024.datum072.translatedRoot
    Elkies28.K28Z024.datum070.exponent Elkies28.K28Z024.datum071.exponent Elkies28.K28Z024.datum072.exponent
    Elkies28.K28Z024.datum070.root Elkies28.K28Z024.datum071.root Elkies28.K28Z024.datum072.root
    71487 71488 71489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum070 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum070 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum070 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum071 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum071 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum071 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum072 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum072 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum072 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145576) =
      [(71487, 2), (71488, 2), (71489, 2)])

/-- Fully split scalar CSR row 145577, above 904781. -/
theorem row_145577 : ordinaryPi (FullData.A.row (145577 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 904781) := ⟨Elkies28.K28Z024.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145577 : Fin 149155) 904781
    Elkies28.K28Z024.datum077.translatedRoot Elkies28.K28Z024.datum078.translatedRoot Elkies28.K28Z024.datum079.translatedRoot
    Elkies28.K28Z024.datum077.exponent Elkies28.K28Z024.datum078.exponent Elkies28.K28Z024.datum079.exponent
    Elkies28.K28Z024.datum077.root Elkies28.K28Z024.datum078.root Elkies28.K28Z024.datum079.root
    71494 71495 71496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum077 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum077 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum077 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum078 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum078 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum078 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum079 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum079 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum079 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145577) =
      [(71494, 2), (71495, 2), (71496, 2)])

/-- Fully split scalar CSR row 145578, above 904793. -/
theorem row_145578 : ordinaryPi (FullData.A.row (145578 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 904793) := ⟨Elkies28.K28Z024.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145578 : Fin 149155) 904793
    Elkies28.K28Z024.datum081.translatedRoot Elkies28.K28Z024.datum082.translatedRoot Elkies28.K28Z024.datum083.translatedRoot
    Elkies28.K28Z024.datum081.exponent Elkies28.K28Z024.datum082.exponent Elkies28.K28Z024.datum083.exponent
    Elkies28.K28Z024.datum081.root Elkies28.K28Z024.datum082.root Elkies28.K28Z024.datum083.root
    71498 71499 71500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum081 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum081 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum081 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum082 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum082 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum082 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum083 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum083 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum083 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145578) =
      [(71498, 2), (71499, 2), (71500, 2)])

/-- Fully split scalar CSR row 145579, above 904823. -/
theorem row_145579 : ordinaryPi (FullData.A.row (145579 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 904823) := ⟨Elkies28.K28Z024.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145579 : Fin 149155) 904823
    Elkies28.K28Z024.datum085.translatedRoot Elkies28.K28Z024.datum086.translatedRoot Elkies28.K28Z024.datum087.translatedRoot
    Elkies28.K28Z024.datum085.exponent Elkies28.K28Z024.datum086.exponent Elkies28.K28Z024.datum087.exponent
    Elkies28.K28Z024.datum085.root Elkies28.K28Z024.datum086.root Elkies28.K28Z024.datum087.root
    71502 71503 71504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum085 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum085 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum085 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum086 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum086 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum086 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum087 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum087 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum087 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145579) =
      [(71502, 2), (71503, 2), (71504, 2)])

/-- Fully split scalar CSR row 145580, above 904919. -/
theorem row_145580 : ordinaryPi (FullData.A.row (145580 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 904919) := ⟨Elkies28.K28Z024.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145580 : Fin 149155) 904919
    Elkies28.K28Z024.datum092.translatedRoot Elkies28.K28Z024.datum093.translatedRoot Elkies28.K28Z024.datum094.translatedRoot
    Elkies28.K28Z024.datum092.exponent Elkies28.K28Z024.datum093.exponent Elkies28.K28Z024.datum094.exponent
    Elkies28.K28Z024.datum092.root Elkies28.K28Z024.datum093.root Elkies28.K28Z024.datum094.root
    71509 71510 71511
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum092 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum092 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum092 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum093 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum093 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum093 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum094 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum094 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum094 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71511, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145580) =
      [(71509, 2), (71510, 2), (71511, 2)])

/-- Fully split scalar CSR row 145581, above 904999. -/
theorem row_145581 : ordinaryPi (FullData.A.row (145581 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 904999) := ⟨Elkies28.K28Z024.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145581 : Fin 149155) 904999
    Elkies28.K28Z024.datum096.translatedRoot Elkies28.K28Z024.datum097.translatedRoot Elkies28.K28Z024.datum098.translatedRoot
    Elkies28.K28Z024.datum096.exponent Elkies28.K28Z024.datum097.exponent Elkies28.K28Z024.datum098.exponent
    Elkies28.K28Z024.datum096.root Elkies28.K28Z024.datum097.root Elkies28.K28Z024.datum098.root
    71513 71514 71515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum096 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum096 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum096 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum097 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum097 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum097 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum098 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum098 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum098 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145581) =
      [(71513, 2), (71514, 2), (71515, 2)])

/-- Fully split scalar CSR row 145582, above 905087. -/
theorem row_145582 : ordinaryPi (FullData.A.row (145582 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 905087) := ⟨Elkies28.K28Z024.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145582 : Fin 149155) 905087
    Elkies28.K28Z024.datum102.translatedRoot Elkies28.K28Z024.datum103.translatedRoot Elkies28.K28Z024.datum104.translatedRoot
    Elkies28.K28Z024.datum102.exponent Elkies28.K28Z024.datum103.exponent Elkies28.K28Z024.datum104.exponent
    Elkies28.K28Z024.datum102.root Elkies28.K28Z024.datum103.root Elkies28.K28Z024.datum104.root
    71519 71520 71521
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum102 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum102 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum102 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum103 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum103 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum103 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum104 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum104 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum104 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71521, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145582) =
      [(71519, 2), (71520, 2), (71521, 2)])

/-- Fully split scalar CSR row 145583, above 905143. -/
theorem row_145583 : ordinaryPi (FullData.A.row (145583 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 905143) := ⟨Elkies28.K28Z024.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145583 : Fin 149155) 905143
    Elkies28.K28Z024.datum107.translatedRoot Elkies28.K28Z024.datum108.translatedRoot Elkies28.K28Z024.datum109.translatedRoot
    Elkies28.K28Z024.datum107.exponent Elkies28.K28Z024.datum108.exponent Elkies28.K28Z024.datum109.exponent
    Elkies28.K28Z024.datum107.root Elkies28.K28Z024.datum108.root Elkies28.K28Z024.datum109.root
    71524 71525 71526
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum107 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum107 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum107 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum108 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum108 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum108 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum109 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum109 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum109 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71526, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145583) =
      [(71524, 2), (71525, 2), (71526, 2)])

/-- Fully split scalar CSR row 145584, above 905207. -/
theorem row_145584 : ordinaryPi (FullData.A.row (145584 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 905207) := ⟨Elkies28.K28Z024.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145584 : Fin 149155) 905207
    Elkies28.K28Z024.datum113.translatedRoot Elkies28.K28Z024.datum114.translatedRoot Elkies28.K28Z024.datum115.translatedRoot
    Elkies28.K28Z024.datum113.exponent Elkies28.K28Z024.datum114.exponent Elkies28.K28Z024.datum115.exponent
    Elkies28.K28Z024.datum113.root Elkies28.K28Z024.datum114.root Elkies28.K28Z024.datum115.root
    71530 71531 71532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum113 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum113 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum113 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum114 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum114 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum114 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum115 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum115 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum115 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145584) =
      [(71530, 2), (71531, 2), (71532, 2)])

/-- Fully split scalar CSR row 145585, above 905269. -/
theorem row_145585 : ordinaryPi (FullData.A.row (145585 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 905269) := ⟨Elkies28.K28Z024.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145585 : Fin 149155) 905269
    Elkies28.K28Z024.datum119.translatedRoot Elkies28.K28Z024.datum120.translatedRoot Elkies28.K28Z024.datum121.translatedRoot
    Elkies28.K28Z024.datum119.exponent Elkies28.K28Z024.datum120.exponent Elkies28.K28Z024.datum121.exponent
    Elkies28.K28Z024.datum119.root Elkies28.K28Z024.datum120.root Elkies28.K28Z024.datum121.root
    71536 71537 71538
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum119 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum119 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum119 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum120 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum120 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum120 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum121 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum121 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum121 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71538, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145585) =
      [(71536, 2), (71537, 2), (71538, 2)])

/-- Fully split scalar CSR row 145586, above 905339. -/
theorem row_145586 : ordinaryPi (FullData.A.row (145586 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 905339) := ⟨Elkies28.K28Z024.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145586 : Fin 149155) 905339
    Elkies28.K28Z024.datum124.translatedRoot Elkies28.K28Z024.datum125.translatedRoot Elkies28.K28Z024.datum126.translatedRoot
    Elkies28.K28Z024.datum124.exponent Elkies28.K28Z024.datum125.exponent Elkies28.K28Z024.datum126.exponent
    Elkies28.K28Z024.datum124.root Elkies28.K28Z024.datum125.root Elkies28.K28Z024.datum126.root
    71541 71542 71543
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum124 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum124 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum124 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum125 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum125 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum125 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum126 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum126 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum126 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71543, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145586) =
      [(71541, 2), (71542, 2), (71543, 2)])

/-- Fully split scalar CSR row 145587, above 905413. -/
theorem row_145587 : ordinaryPi (FullData.A.row (145587 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 905413) := ⟨Elkies28.K28Z024.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145587 : Fin 149155) 905413
    Elkies28.K28Z024.datum129.translatedRoot Elkies28.K28Z024.datum130.translatedRoot Elkies28.K28Z024.datum131.translatedRoot
    Elkies28.K28Z024.datum129.exponent Elkies28.K28Z024.datum130.exponent Elkies28.K28Z024.datum131.exponent
    Elkies28.K28Z024.datum129.root Elkies28.K28Z024.datum130.root Elkies28.K28Z024.datum131.root
    71546 71547 71548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum129 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum129 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum129 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum130 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum130 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum130 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum131 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum131 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum131 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145587) =
      [(71546, 2), (71547, 2), (71548, 2)])

/-- Fully split scalar CSR row 145588, above 905491. -/
theorem row_145588 : ordinaryPi (FullData.A.row (145588 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 905491) := ⟨Elkies28.K28Z024.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145588 : Fin 149155) 905491
    Elkies28.K28Z024.datum135.translatedRoot Elkies28.K28Z024.datum136.translatedRoot Elkies28.K28Z024.datum137.translatedRoot
    Elkies28.K28Z024.datum135.exponent Elkies28.K28Z024.datum136.exponent Elkies28.K28Z024.datum137.exponent
    Elkies28.K28Z024.datum135.root Elkies28.K28Z024.datum136.root Elkies28.K28Z024.datum137.root
    71552 71553 71554
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum135 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum135 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum135 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum136 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum136 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum136 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum137 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum137 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum137 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71554, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145588) =
      [(71552, 2), (71553, 2), (71554, 2)])

/-- Fully split scalar CSR row 145589, above 905497. -/
theorem row_145589 : ordinaryPi (FullData.A.row (145589 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 905497) := ⟨Elkies28.K28Z024.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145589 : Fin 149155) 905497
    Elkies28.K28Z024.datum138.translatedRoot Elkies28.K28Z024.datum139.translatedRoot Elkies28.K28Z024.datum140.translatedRoot
    Elkies28.K28Z024.datum138.exponent Elkies28.K28Z024.datum139.exponent Elkies28.K28Z024.datum140.exponent
    Elkies28.K28Z024.datum138.root Elkies28.K28Z024.datum139.root Elkies28.K28Z024.datum140.root
    71555 71556 71557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum138 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum138 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum138 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum139 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum139 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum139 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum140 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum140 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum140 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145589) =
      [(71555, 2), (71556, 2), (71557, 2)])

/-- Fully split scalar CSR row 145590, above 905581. -/
theorem row_145590 : ordinaryPi (FullData.A.row (145590 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 905581) := ⟨Elkies28.K28Z024.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145590 : Fin 149155) 905581
    Elkies28.K28Z024.datum142.translatedRoot Elkies28.K28Z024.datum143.translatedRoot Elkies28.K28Z024.datum144.translatedRoot
    Elkies28.K28Z024.datum142.exponent Elkies28.K28Z024.datum143.exponent Elkies28.K28Z024.datum144.exponent
    Elkies28.K28Z024.datum142.root Elkies28.K28Z024.datum143.root Elkies28.K28Z024.datum144.root
    71559 71560 71561
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum142 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum142 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum142 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum143 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum143 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum143 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum144 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum144 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum144 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71561, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145590) =
      [(71559, 2), (71560, 2), (71561, 2)])

/-- Fully split scalar CSR row 145591, above 905647. -/
theorem row_145591 : ordinaryPi (FullData.A.row (145591 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 905647) := ⟨Elkies28.K28Z024.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145591 : Fin 149155) 905647
    Elkies28.K28Z024.datum149.translatedRoot Elkies28.K28Z024.datum150.translatedRoot Elkies28.K28Z024.datum151.translatedRoot
    Elkies28.K28Z024.datum149.exponent Elkies28.K28Z024.datum150.exponent Elkies28.K28Z024.datum151.exponent
    Elkies28.K28Z024.datum149.root Elkies28.K28Z024.datum150.root Elkies28.K28Z024.datum151.root
    71566 71567 71568
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum149 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum149 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum149 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum150 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum150 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum150 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum151 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum151 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum151 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71568, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145591) =
      [(71566, 2), (71567, 2), (71568, 2)])

/-- Fully split scalar CSR row 145592, above 905651. -/
theorem row_145592 : ordinaryPi (FullData.A.row (145592 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 905651) := ⟨Elkies28.K28Z024.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145592 : Fin 149155) 905651
    Elkies28.K28Z024.datum152.translatedRoot Elkies28.K28Z024.datum153.translatedRoot Elkies28.K28Z024.datum154.translatedRoot
    Elkies28.K28Z024.datum152.exponent Elkies28.K28Z024.datum153.exponent Elkies28.K28Z024.datum154.exponent
    Elkies28.K28Z024.datum152.root Elkies28.K28Z024.datum153.root Elkies28.K28Z024.datum154.root
    71569 71570 71571
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum152 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum152 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum152 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum153 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum153 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum153 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum154 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum154 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum154 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71571, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145592) =
      [(71569, 2), (71570, 2), (71571, 2)])

/-- Fully split scalar CSR row 145593, above 905687. -/
theorem row_145593 : ordinaryPi (FullData.A.row (145593 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 905687) := ⟨Elkies28.K28Z024.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145593 : Fin 149155) 905687
    Elkies28.K28Z024.datum158.translatedRoot Elkies28.K28Z024.datum159.translatedRoot Elkies28.K28Z024.datum160.translatedRoot
    Elkies28.K28Z024.datum158.exponent Elkies28.K28Z024.datum159.exponent Elkies28.K28Z024.datum160.exponent
    Elkies28.K28Z024.datum158.root Elkies28.K28Z024.datum159.root Elkies28.K28Z024.datum160.root
    71575 71576 71577
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum158 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum158 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum158 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum159 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum159 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum159 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum160 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum160 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum160 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71577, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145593) =
      [(71575, 2), (71576, 2), (71577, 2)])

/-- Fully split scalar CSR row 145594, above 905897. -/
theorem row_145594 : ordinaryPi (FullData.A.row (145594 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 905897) := ⟨Elkies28.K28Z024.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145594 : Fin 149155) 905897
    Elkies28.K28Z024.datum170.translatedRoot Elkies28.K28Z024.datum171.translatedRoot Elkies28.K28Z024.datum172.translatedRoot
    Elkies28.K28Z024.datum170.exponent Elkies28.K28Z024.datum171.exponent Elkies28.K28Z024.datum172.exponent
    Elkies28.K28Z024.datum170.root Elkies28.K28Z024.datum171.root Elkies28.K28Z024.datum172.root
    71587 71588 71589
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum170 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum170 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum170 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum171 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum171 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum171 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum172 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum172 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum172 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71589, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145594) =
      [(71587, 2), (71588, 2), (71589, 2)])

/-- Fully split scalar CSR row 145595, above 906013. -/
theorem row_145595 : ordinaryPi (FullData.A.row (145595 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 906013) := ⟨Elkies28.K28Z024.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145595 : Fin 149155) 906013
    Elkies28.K28Z024.datum180.translatedRoot Elkies28.K28Z024.datum181.translatedRoot Elkies28.K28Z024.datum182.translatedRoot
    Elkies28.K28Z024.datum180.exponent Elkies28.K28Z024.datum181.exponent Elkies28.K28Z024.datum182.exponent
    Elkies28.K28Z024.datum180.root Elkies28.K28Z024.datum181.root Elkies28.K28Z024.datum182.root
    71597 71598 71599
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum180 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum180 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum180 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum181 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum181 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum181 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum182 ∈ Elkies28.K28C357.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum182 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum182 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71599, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145595) =
      [(71597, 2), (71598, 2), (71599, 2)])

/-- Fully split scalar CSR row 145596, above 906023. -/
theorem row_145596 : ordinaryPi (FullData.A.row (145596 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 906023) := ⟨Elkies28.K28Z024.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145596 : Fin 149155) 906023
    Elkies28.K28Z024.datum183.translatedRoot Elkies28.K28Z024.datum184.translatedRoot Elkies28.K28Z024.datum185.translatedRoot
    Elkies28.K28Z024.datum183.exponent Elkies28.K28Z024.datum184.exponent Elkies28.K28Z024.datum185.exponent
    Elkies28.K28Z024.datum183.root Elkies28.K28Z024.datum184.root Elkies28.K28Z024.datum185.root
    71600 71601 71602
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum183 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum183 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum183 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum184 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum184 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum184 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum185 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum185 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum185 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71602, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145596) =
      [(71600, 2), (71601, 2), (71602, 2)])

/-- Fully split scalar CSR row 145597, above 906089. -/
theorem row_145597 : ordinaryPi (FullData.A.row (145597 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 906089) := ⟨Elkies28.K28Z024.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145597 : Fin 149155) 906089
    Elkies28.K28Z024.datum188.translatedRoot Elkies28.K28Z024.datum189.translatedRoot Elkies28.K28Z024.datum190.translatedRoot
    Elkies28.K28Z024.datum188.exponent Elkies28.K28Z024.datum189.exponent Elkies28.K28Z024.datum190.exponent
    Elkies28.K28Z024.datum188.root Elkies28.K28Z024.datum189.root Elkies28.K28Z024.datum190.root
    71605 71606 71607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum188 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum188 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum188 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum189 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum189 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum189 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum190 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum190 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum190 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145597) =
      [(71605, 2), (71606, 2), (71607, 2)])

/-- Fully split scalar CSR row 145598, above 906197. -/
theorem row_145598 : ordinaryPi (FullData.A.row (145598 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 906197) := ⟨Elkies28.K28Z024.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145598 : Fin 149155) 906197
    Elkies28.K28Z024.datum196.translatedRoot Elkies28.K28Z024.datum197.translatedRoot Elkies28.K28Z024.datum198.translatedRoot
    Elkies28.K28Z024.datum196.exponent Elkies28.K28Z024.datum197.exponent Elkies28.K28Z024.datum198.exponent
    Elkies28.K28Z024.datum196.root Elkies28.K28Z024.datum197.root Elkies28.K28Z024.datum198.root
    71613 71614 71615
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum196 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum196 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum196 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum197 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum197 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum197 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum198 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum198 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum198 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71615, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145598) =
      [(71613, 2), (71614, 2), (71615, 2)])

/-- Fully split scalar CSR row 145599, above 906317. -/
theorem row_145599 : ordinaryPi (FullData.A.row (145599 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 906317) := ⟨Elkies28.K28Z024.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145599 : Fin 149155) 906317
    Elkies28.K28Z024.datum203.translatedRoot Elkies28.K28Z024.datum204.translatedRoot Elkies28.K28Z024.datum205.translatedRoot
    Elkies28.K28Z024.datum203.exponent Elkies28.K28Z024.datum204.exponent Elkies28.K28Z024.datum205.exponent
    Elkies28.K28Z024.datum203.root Elkies28.K28Z024.datum204.root Elkies28.K28Z024.datum205.root
    71620 71621 71622
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum203 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum203 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum203 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum204 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum204 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum204 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum205 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum205 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum205 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71622, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145599) =
      [(71620, 2), (71621, 2), (71622, 2)])

/-- Fully split scalar CSR row 145600, above 906331. -/
theorem row_145600 : ordinaryPi (FullData.A.row (145600 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 906331) := ⟨Elkies28.K28Z024.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145600 : Fin 149155) 906331
    Elkies28.K28Z024.datum207.translatedRoot Elkies28.K28Z024.datum208.translatedRoot Elkies28.K28Z024.datum209.translatedRoot
    Elkies28.K28Z024.datum207.exponent Elkies28.K28Z024.datum208.exponent Elkies28.K28Z024.datum209.exponent
    Elkies28.K28Z024.datum207.root Elkies28.K28Z024.datum208.root Elkies28.K28Z024.datum209.root
    71624 71625 71626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum207 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum207 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum207 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum208 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum208 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum208 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum209 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum209 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum209 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145600) =
      [(71624, 2), (71625, 2), (71626, 2)])

/-- Fully split scalar CSR row 145601, above 906523. -/
theorem row_145601 : ordinaryPi (FullData.A.row (145601 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 906523) := ⟨Elkies28.K28Z024.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145601 : Fin 149155) 906523
    Elkies28.K28Z024.datum221.translatedRoot Elkies28.K28Z024.datum222.translatedRoot Elkies28.K28Z024.datum223.translatedRoot
    Elkies28.K28Z024.datum221.exponent Elkies28.K28Z024.datum222.exponent Elkies28.K28Z024.datum223.exponent
    Elkies28.K28Z024.datum221.root Elkies28.K28Z024.datum222.root Elkies28.K28Z024.datum223.root
    71638 71639 71640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum221 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum221 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum221 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum222 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum222 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum222 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum223 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum223 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum223 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145601) =
      [(71638, 2), (71639, 2), (71640, 2)])

/-- Fully split scalar CSR row 145602, above 906541. -/
theorem row_145602 : ordinaryPi (FullData.A.row (145602 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 906541) := ⟨Elkies28.K28Z024.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145602 : Fin 149155) 906541
    Elkies28.K28Z024.datum224.translatedRoot Elkies28.K28Z024.datum225.translatedRoot Elkies28.K28Z024.datum226.translatedRoot
    Elkies28.K28Z024.datum224.exponent Elkies28.K28Z024.datum225.exponent Elkies28.K28Z024.datum226.exponent
    Elkies28.K28Z024.datum224.root Elkies28.K28Z024.datum225.root Elkies28.K28Z024.datum226.root
    71641 71642 71643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum224 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum224 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum224 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum225 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum225 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum225 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum226 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum226 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum226 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145602) =
      [(71641, 2), (71642, 2), (71643, 2)])

/-- Fully split scalar CSR row 145603, above 906557. -/
theorem row_145603 : ordinaryPi (FullData.A.row (145603 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 906557) := ⟨Elkies28.K28Z024.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145603 : Fin 149155) 906557
    Elkies28.K28Z024.datum227.translatedRoot Elkies28.K28Z024.datum228.translatedRoot Elkies28.K28Z024.datum229.translatedRoot
    Elkies28.K28Z024.datum227.exponent Elkies28.K28Z024.datum228.exponent Elkies28.K28Z024.datum229.exponent
    Elkies28.K28Z024.datum227.root Elkies28.K28Z024.datum228.root Elkies28.K28Z024.datum229.root
    71644 71645 71646
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum227 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum227 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum227 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum228 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum228 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum228 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum229 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum229 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum229 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71646, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145603) =
      [(71644, 2), (71645, 2), (71646, 2)])

/-- Fully split scalar CSR row 145604, above 906649. -/
theorem row_145604 : ordinaryPi (FullData.A.row (145604 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 906649) := ⟨Elkies28.K28Z024.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145604 : Fin 149155) 906649
    Elkies28.K28Z024.datum233.translatedRoot Elkies28.K28Z024.datum234.translatedRoot Elkies28.K28Z024.datum235.translatedRoot
    Elkies28.K28Z024.datum233.exponent Elkies28.K28Z024.datum234.exponent Elkies28.K28Z024.datum235.exponent
    Elkies28.K28Z024.datum233.root Elkies28.K28Z024.datum234.root Elkies28.K28Z024.datum235.root
    71650 71651 71652
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum233 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum233 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum233 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum234 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum234 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum234 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum235 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum235 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum235 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71652, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145604) =
      [(71650, 2), (71651, 2), (71652, 2)])

/-- Fully split scalar CSR row 145605, above 906757. -/
theorem row_145605 : ordinaryPi (FullData.A.row (145605 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 906757) := ⟨Elkies28.K28Z024.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145605 : Fin 149155) 906757
    Elkies28.K28Z024.datum242.translatedRoot Elkies28.K28Z024.datum243.translatedRoot Elkies28.K28Z024.datum244.translatedRoot
    Elkies28.K28Z024.datum242.exponent Elkies28.K28Z024.datum243.exponent Elkies28.K28Z024.datum244.exponent
    Elkies28.K28Z024.datum242.root Elkies28.K28Z024.datum243.root Elkies28.K28Z024.datum244.root
    71659 71660 71661
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum242 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum242 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum242 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum243 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum243 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum243 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum244 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum244 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum244 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71661, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145605) =
      [(71659, 2), (71660, 2), (71661, 2)])

/-- Fully split scalar CSR row 145606, above 906869. -/
theorem row_145606 : ordinaryPi (FullData.A.row (145606 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 906869) := ⟨Elkies28.K28Z024.datum248.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145606 : Fin 149155) 906869
    Elkies28.K28Z024.datum248.translatedRoot Elkies28.K28Z024.datum249.translatedRoot Elkies28.K28Z024.datum250.translatedRoot
    Elkies28.K28Z024.datum248.exponent Elkies28.K28Z024.datum249.exponent Elkies28.K28Z024.datum250.exponent
    Elkies28.K28Z024.datum248.root Elkies28.K28Z024.datum249.root Elkies28.K28Z024.datum250.root
    71665 71666 71667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum248 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum248 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum248 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum249 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum249 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum249 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum250 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum250 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum250 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145606) =
      [(71665, 2), (71666, 2), (71667, 2)])

/-- Fully split scalar CSR row 145607, above 906949. -/
theorem row_145607 : ordinaryPi (FullData.A.row (145607 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 906949) := ⟨Elkies28.K28Z024.datum255.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145607 : Fin 149155) 906949
    Elkies28.K28Z024.datum255.translatedRoot Elkies28.K28Z024.datum256.translatedRoot Elkies28.K28Z024.datum257.translatedRoot
    Elkies28.K28Z024.datum255.exponent Elkies28.K28Z024.datum256.exponent Elkies28.K28Z024.datum257.exponent
    Elkies28.K28Z024.datum255.root Elkies28.K28Z024.datum256.root Elkies28.K28Z024.datum257.root
    71672 71673 71674
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum255 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum255 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum255 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum256 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum256 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum256 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum257 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum257 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum257 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71674, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145607) =
      [(71672, 2), (71673, 2), (71674, 2)])

/-- Fully split scalar CSR row 145608, above 906973. -/
theorem row_145608 : ordinaryPi (FullData.A.row (145608 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 906973) := ⟨Elkies28.K28Z024.datum258.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145608 : Fin 149155) 906973
    Elkies28.K28Z024.datum258.translatedRoot Elkies28.K28Z024.datum259.translatedRoot Elkies28.K28Z024.datum260.translatedRoot
    Elkies28.K28Z024.datum258.exponent Elkies28.K28Z024.datum259.exponent Elkies28.K28Z024.datum260.exponent
    Elkies28.K28Z024.datum258.root Elkies28.K28Z024.datum259.root Elkies28.K28Z024.datum260.root
    71675 71676 71677
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum258 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum258 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum258 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum259 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum259 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum259 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum260 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum260 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum260 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71677, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145608) =
      [(71675, 2), (71676, 2), (71677, 2)])

/-- Fully split scalar CSR row 145609, above 907073. -/
theorem row_145609 : ordinaryPi (FullData.A.row (145609 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907073) := ⟨Elkies28.K28Z024.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145609 : Fin 149155) 907073
    Elkies28.K28Z024.datum262.translatedRoot Elkies28.K28Z024.datum263.translatedRoot Elkies28.K28Z024.datum264.translatedRoot
    Elkies28.K28Z024.datum262.exponent Elkies28.K28Z024.datum263.exponent Elkies28.K28Z024.datum264.exponent
    Elkies28.K28Z024.datum262.root Elkies28.K28Z024.datum263.root Elkies28.K28Z024.datum264.root
    71679 71680 71681
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum262 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum262 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum262 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum263 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum263 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum263 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum264 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum264 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum264 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71681, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145609) =
      [(71679, 2), (71680, 2), (71681, 2)])

/-- Fully split scalar CSR row 145610, above 907163. -/
theorem row_145610 : ordinaryPi (FullData.A.row (145610 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907163) := ⟨Elkies28.K28Z024.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145610 : Fin 149155) 907163
    Elkies28.K28Z024.datum268.translatedRoot Elkies28.K28Z024.datum269.translatedRoot Elkies28.K28Z024.datum270.translatedRoot
    Elkies28.K28Z024.datum268.exponent Elkies28.K28Z024.datum269.exponent Elkies28.K28Z024.datum270.exponent
    Elkies28.K28Z024.datum268.root Elkies28.K28Z024.datum269.root Elkies28.K28Z024.datum270.root
    71685 71686 71687
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum268 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum268 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum268 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum269 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum269 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum269 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum270 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum270 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum270 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71687, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145610) =
      [(71685, 2), (71686, 2), (71687, 2)])

/-- Fully split scalar CSR row 145611, above 907183. -/
theorem row_145611 : ordinaryPi (FullData.A.row (145611 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907183) := ⟨Elkies28.K28Z024.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145611 : Fin 149155) 907183
    Elkies28.K28Z024.datum271.translatedRoot Elkies28.K28Z024.datum272.translatedRoot Elkies28.K28Z024.datum273.translatedRoot
    Elkies28.K28Z024.datum271.exponent Elkies28.K28Z024.datum272.exponent Elkies28.K28Z024.datum273.exponent
    Elkies28.K28Z024.datum271.root Elkies28.K28Z024.datum272.root Elkies28.K28Z024.datum273.root
    71688 71689 71690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum271 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum271 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum271 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum272 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum272 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum272 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum273 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum273 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum273 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145611) =
      [(71688, 2), (71689, 2), (71690, 2)])

/-- Fully split scalar CSR row 145612, above 907217. -/
theorem row_145612 : ordinaryPi (FullData.A.row (145612 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907217) := ⟨Elkies28.K28Z024.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145612 : Fin 149155) 907217
    Elkies28.K28Z024.datum277.translatedRoot Elkies28.K28Z024.datum278.translatedRoot Elkies28.K28Z024.datum279.translatedRoot
    Elkies28.K28Z024.datum277.exponent Elkies28.K28Z024.datum278.exponent Elkies28.K28Z024.datum279.exponent
    Elkies28.K28Z024.datum277.root Elkies28.K28Z024.datum278.root Elkies28.K28Z024.datum279.root
    71694 71695 71696
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum277 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum277 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum277 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum278 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum278 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum278 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum279 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum279 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum279 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71696, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145612) =
      [(71694, 2), (71695, 2), (71696, 2)])

/-- Fully split scalar CSR row 145613, above 907237. -/
theorem row_145613 : ordinaryPi (FullData.A.row (145613 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907237) := ⟨Elkies28.K28Z024.datum280.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145613 : Fin 149155) 907237
    Elkies28.K28Z024.datum280.translatedRoot Elkies28.K28Z024.datum281.translatedRoot Elkies28.K28Z024.datum282.translatedRoot
    Elkies28.K28Z024.datum280.exponent Elkies28.K28Z024.datum281.exponent Elkies28.K28Z024.datum282.exponent
    Elkies28.K28Z024.datum280.root Elkies28.K28Z024.datum281.root Elkies28.K28Z024.datum282.root
    71697 71698 71699
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum280 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum280 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum280 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum281 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum281 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum281 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum282 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum282 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum282 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71699, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145613) =
      [(71697, 2), (71698, 2), (71699, 2)])

/-- Fully split scalar CSR row 145614, above 907363. -/
theorem row_145614 : ordinaryPi (FullData.A.row (145614 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907363) := ⟨Elkies28.K28Z024.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145614 : Fin 149155) 907363
    Elkies28.K28Z024.datum286.translatedRoot Elkies28.K28Z024.datum287.translatedRoot Elkies28.K28Z024.datum288.translatedRoot
    Elkies28.K28Z024.datum286.exponent Elkies28.K28Z024.datum287.exponent Elkies28.K28Z024.datum288.exponent
    Elkies28.K28Z024.datum286.root Elkies28.K28Z024.datum287.root Elkies28.K28Z024.datum288.root
    71703 71704 71705
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum286 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum286 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum286 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum287 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum287 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum287 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum288 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum288 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum288 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71705, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145614) =
      [(71703, 2), (71704, 2), (71705, 2)])

/-- Fully split scalar CSR row 145615, above 907369. -/
theorem row_145615 : ordinaryPi (FullData.A.row (145615 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907369) := ⟨Elkies28.K28Z024.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145615 : Fin 149155) 907369
    Elkies28.K28Z024.datum290.translatedRoot Elkies28.K28Z024.datum291.translatedRoot Elkies28.K28Z024.datum292.translatedRoot
    Elkies28.K28Z024.datum290.exponent Elkies28.K28Z024.datum291.exponent Elkies28.K28Z024.datum292.exponent
    Elkies28.K28Z024.datum290.root Elkies28.K28Z024.datum291.root Elkies28.K28Z024.datum292.root
    71707 71708 71709
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum290 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum290 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum290 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum291 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum291 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum291 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum292 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum292 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum292 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71709, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145615) =
      [(71707, 2), (71708, 2), (71709, 2)])

/-- Fully split scalar CSR row 145616, above 907391. -/
theorem row_145616 : ordinaryPi (FullData.A.row (145616 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907391) := ⟨Elkies28.K28Z024.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145616 : Fin 149155) 907391
    Elkies28.K28Z024.datum293.translatedRoot Elkies28.K28Z024.datum294.translatedRoot Elkies28.K28Z024.datum295.translatedRoot
    Elkies28.K28Z024.datum293.exponent Elkies28.K28Z024.datum294.exponent Elkies28.K28Z024.datum295.exponent
    Elkies28.K28Z024.datum293.root Elkies28.K28Z024.datum294.root Elkies28.K28Z024.datum295.root
    71710 71711 71712
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum293 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum293 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum293 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum294 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum294 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum294 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum295 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum295 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum295 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71712, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145616) =
      [(71710, 2), (71711, 2), (71712, 2)])

/-- Fully split scalar CSR row 145617, above 907427. -/
theorem row_145617 : ordinaryPi (FullData.A.row (145617 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907427) := ⟨Elkies28.K28Z024.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145617 : Fin 149155) 907427
    Elkies28.K28Z024.datum297.translatedRoot Elkies28.K28Z024.datum298.translatedRoot Elkies28.K28Z024.datum299.translatedRoot
    Elkies28.K28Z024.datum297.exponent Elkies28.K28Z024.datum298.exponent Elkies28.K28Z024.datum299.exponent
    Elkies28.K28Z024.datum297.root Elkies28.K28Z024.datum298.root Elkies28.K28Z024.datum299.root
    71714 71715 71716
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum297 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum297 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum297 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum298 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum298 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum298 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum299 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum299 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum299 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71716, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145617) =
      [(71714, 2), (71715, 2), (71716, 2)])

/-- Fully split scalar CSR row 145618, above 907457. -/
theorem row_145618 : ordinaryPi (FullData.A.row (145618 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907457) := ⟨Elkies28.K28Z024.datum302.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145618 : Fin 149155) 907457
    Elkies28.K28Z024.datum302.translatedRoot Elkies28.K28Z024.datum303.translatedRoot Elkies28.K28Z024.datum304.translatedRoot
    Elkies28.K28Z024.datum302.exponent Elkies28.K28Z024.datum303.exponent Elkies28.K28Z024.datum304.exponent
    Elkies28.K28Z024.datum302.root Elkies28.K28Z024.datum303.root Elkies28.K28Z024.datum304.root
    71719 71720 71721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum302 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum302 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum302 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum303 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum303 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum303 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum304 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum304 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum304 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145618) =
      [(71719, 2), (71720, 2), (71721, 2)])

/-- Fully split scalar CSR row 145619, above 907493. -/
theorem row_145619 : ordinaryPi (FullData.A.row (145619 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907493) := ⟨Elkies28.K28Z024.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145619 : Fin 149155) 907493
    Elkies28.K28Z024.datum307.translatedRoot Elkies28.K28Z024.datum308.translatedRoot Elkies28.K28Z024.datum309.translatedRoot
    Elkies28.K28Z024.datum307.exponent Elkies28.K28Z024.datum308.exponent Elkies28.K28Z024.datum309.exponent
    Elkies28.K28Z024.datum307.root Elkies28.K28Z024.datum308.root Elkies28.K28Z024.datum309.root
    71724 71725 71726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum307 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum307 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum307 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum308 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum308 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum308 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum309 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum309 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum309 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145619) =
      [(71724, 2), (71725, 2), (71726, 2)])

/-- Fully split scalar CSR row 145620, above 907549. -/
theorem row_145620 : ordinaryPi (FullData.A.row (145620 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907549) := ⟨Elkies28.K28Z024.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145620 : Fin 149155) 907549
    Elkies28.K28Z024.datum312.translatedRoot Elkies28.K28Z024.datum313.translatedRoot Elkies28.K28Z024.datum314.translatedRoot
    Elkies28.K28Z024.datum312.exponent Elkies28.K28Z024.datum313.exponent Elkies28.K28Z024.datum314.exponent
    Elkies28.K28Z024.datum312.root Elkies28.K28Z024.datum313.root Elkies28.K28Z024.datum314.root
    71729 71730 71731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum312 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum312 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum312 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum313 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum313 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum313 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum314 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum314 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum314 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145620) =
      [(71729, 2), (71730, 2), (71731, 2)])

/-- Fully split scalar CSR row 145621, above 907693. -/
theorem row_145621 : ordinaryPi (FullData.A.row (145621 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907693) := ⟨Elkies28.K28Z024.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145621 : Fin 149155) 907693
    Elkies28.K28Z024.datum320.translatedRoot Elkies28.K28Z024.datum321.translatedRoot Elkies28.K28Z024.datum322.translatedRoot
    Elkies28.K28Z024.datum320.exponent Elkies28.K28Z024.datum321.exponent Elkies28.K28Z024.datum322.exponent
    Elkies28.K28Z024.datum320.root Elkies28.K28Z024.datum321.root Elkies28.K28Z024.datum322.root
    71737 71738 71739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum320 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum320 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum320 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum321 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum321 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum321 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum322 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum322 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum322 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145621) =
      [(71737, 2), (71738, 2), (71739, 2)])

/-- Fully split scalar CSR row 145622, above 907723. -/
theorem row_145622 : ordinaryPi (FullData.A.row (145622 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907723) := ⟨Elkies28.K28Z024.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145622 : Fin 149155) 907723
    Elkies28.K28Z024.datum323.translatedRoot Elkies28.K28Z024.datum324.translatedRoot Elkies28.K28Z024.datum325.translatedRoot
    Elkies28.K28Z024.datum323.exponent Elkies28.K28Z024.datum324.exponent Elkies28.K28Z024.datum325.exponent
    Elkies28.K28Z024.datum323.root Elkies28.K28Z024.datum324.root Elkies28.K28Z024.datum325.root
    71740 71741 71742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum323 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum323 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum323 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum324 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum324 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum324 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum325 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum325 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum325 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145622) =
      [(71740, 2), (71741, 2), (71742, 2)])

/-- Fully split scalar CSR row 145623, above 907807. -/
theorem row_145623 : ordinaryPi (FullData.A.row (145623 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907807) := ⟨Elkies28.K28Z024.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145623 : Fin 149155) 907807
    Elkies28.K28Z024.datum328.translatedRoot Elkies28.K28Z024.datum329.translatedRoot Elkies28.K28Z024.datum330.translatedRoot
    Elkies28.K28Z024.datum328.exponent Elkies28.K28Z024.datum329.exponent Elkies28.K28Z024.datum330.exponent
    Elkies28.K28Z024.datum328.root Elkies28.K28Z024.datum329.root Elkies28.K28Z024.datum330.root
    71745 71746 71747
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum328 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum328 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum328 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum329 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum329 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum329 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum330 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum330 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum330 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71747, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145623) =
      [(71745, 2), (71746, 2), (71747, 2)])

/-- Fully split scalar CSR row 145624, above 907843. -/
theorem row_145624 : ordinaryPi (FullData.A.row (145624 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907843) := ⟨Elkies28.K28Z024.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145624 : Fin 149155) 907843
    Elkies28.K28Z024.datum333.translatedRoot Elkies28.K28Z024.datum334.translatedRoot Elkies28.K28Z024.datum335.translatedRoot
    Elkies28.K28Z024.datum333.exponent Elkies28.K28Z024.datum334.exponent Elkies28.K28Z024.datum335.exponent
    Elkies28.K28Z024.datum333.root Elkies28.K28Z024.datum334.root Elkies28.K28Z024.datum335.root
    71750 71751 71752
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum333 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum333 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum333 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum334 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum334 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum334 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum335 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum335 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum335 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71752, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145624) =
      [(71750, 2), (71751, 2), (71752, 2)])

/-- Fully split scalar CSR row 145625, above 908003. -/
theorem row_145625 : ordinaryPi (FullData.A.row (145625 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 908003) := ⟨Elkies28.K28Z024.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145625 : Fin 149155) 908003
    Elkies28.K28Z024.datum344.translatedRoot Elkies28.K28Z024.datum345.translatedRoot Elkies28.K28Z024.datum346.translatedRoot
    Elkies28.K28Z024.datum344.exponent Elkies28.K28Z024.datum345.exponent Elkies28.K28Z024.datum346.exponent
    Elkies28.K28Z024.datum344.root Elkies28.K28Z024.datum345.root Elkies28.K28Z024.datum346.root
    71761 71762 71763
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum344 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum344 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum344 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum345 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum345 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum345 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum346 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum346 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum346 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71763, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145625) =
      [(71761, 2), (71762, 2), (71763, 2)])

/-- Fully split scalar CSR row 145626, above 908041. -/
theorem row_145626 : ordinaryPi (FullData.A.row (145626 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 908041) := ⟨Elkies28.K28Z024.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145626 : Fin 149155) 908041
    Elkies28.K28Z024.datum347.translatedRoot Elkies28.K28Z024.datum348.translatedRoot Elkies28.K28Z024.datum349.translatedRoot
    Elkies28.K28Z024.datum347.exponent Elkies28.K28Z024.datum348.exponent Elkies28.K28Z024.datum349.exponent
    Elkies28.K28Z024.datum347.root Elkies28.K28Z024.datum348.root Elkies28.K28Z024.datum349.root
    71764 71765 71766
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum347 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum347 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum347 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum348 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum348 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum348 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum349 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum349 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum349 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71766, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145626) =
      [(71764, 2), (71765, 2), (71766, 2)])

/-- Fully split scalar CSR row 145627, above 908221. -/
theorem row_145627 : ordinaryPi (FullData.A.row (145627 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 908221) := ⟨Elkies28.K28Z024.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145627 : Fin 149155) 908221
    Elkies28.K28Z024.datum355.translatedRoot Elkies28.K28Z024.datum356.translatedRoot Elkies28.K28Z024.datum357.translatedRoot
    Elkies28.K28Z024.datum355.exponent Elkies28.K28Z024.datum356.exponent Elkies28.K28Z024.datum357.exponent
    Elkies28.K28Z024.datum355.root Elkies28.K28Z024.datum356.root Elkies28.K28Z024.datum357.root
    71772 71773 71774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum355 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum355 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum355 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum356 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum356 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum356 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum357 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum357 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum357 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145627) =
      [(71772, 2), (71773, 2), (71774, 2)])

/-- Fully split scalar CSR row 145628, above 908377. -/
theorem row_145628 : ordinaryPi (FullData.A.row (145628 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 908377) := ⟨Elkies28.K28Z024.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145628 : Fin 149155) 908377
    Elkies28.K28Z024.datum364.translatedRoot Elkies28.K28Z024.datum365.translatedRoot Elkies28.K28Z024.datum366.translatedRoot
    Elkies28.K28Z024.datum364.exponent Elkies28.K28Z024.datum365.exponent Elkies28.K28Z024.datum366.exponent
    Elkies28.K28Z024.datum364.root Elkies28.K28Z024.datum365.root Elkies28.K28Z024.datum366.root
    71781 71782 71783
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum364 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum364 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum364 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum365 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum365 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum365 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum366 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum366 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum366 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71783, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145628) =
      [(71781, 2), (71782, 2), (71783, 2)])

/-- Fully split scalar CSR row 145629, above 908449. -/
theorem row_145629 : ordinaryPi (FullData.A.row (145629 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 908449) := ⟨Elkies28.K28Z024.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145629 : Fin 149155) 908449
    Elkies28.K28Z024.datum368.translatedRoot Elkies28.K28Z024.datum369.translatedRoot Elkies28.K28Z024.datum370.translatedRoot
    Elkies28.K28Z024.datum368.exponent Elkies28.K28Z024.datum369.exponent Elkies28.K28Z024.datum370.exponent
    Elkies28.K28Z024.datum368.root Elkies28.K28Z024.datum369.root Elkies28.K28Z024.datum370.root
    71785 71786 71787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum368 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum368 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum368 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum369 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum369 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum369 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum370 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum370 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum370 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145629) =
      [(71785, 2), (71786, 2), (71787, 2)])

/-- Fully split scalar CSR row 145630, above 908459. -/
theorem row_145630 : ordinaryPi (FullData.A.row (145630 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 908459) := ⟨Elkies28.K28Z024.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145630 : Fin 149155) 908459
    Elkies28.K28Z024.datum371.translatedRoot Elkies28.K28Z024.datum372.translatedRoot Elkies28.K28Z024.datum373.translatedRoot
    Elkies28.K28Z024.datum371.exponent Elkies28.K28Z024.datum372.exponent Elkies28.K28Z024.datum373.exponent
    Elkies28.K28Z024.datum371.root Elkies28.K28Z024.datum372.root Elkies28.K28Z024.datum373.root
    71788 71789 71790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum371 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum371 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum371 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum372 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum372 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum372 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum373 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum373 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum373 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145630) =
      [(71788, 2), (71789, 2), (71790, 2)])

/-- Fully split scalar CSR row 145631, above 908527. -/
theorem row_145631 : ordinaryPi (FullData.A.row (145631 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 908527) := ⟨Elkies28.K28Z024.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145631 : Fin 149155) 908527
    Elkies28.K28Z024.datum376.translatedRoot Elkies28.K28Z024.datum377.translatedRoot Elkies28.K28Z024.datum378.translatedRoot
    Elkies28.K28Z024.datum376.exponent Elkies28.K28Z024.datum377.exponent Elkies28.K28Z024.datum378.exponent
    Elkies28.K28Z024.datum376.root Elkies28.K28Z024.datum377.root Elkies28.K28Z024.datum378.root
    71793 71794 71795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum376 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum376 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum376 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum377 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum377 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum377 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum378 ∈ Elkies28.K28C358.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum378 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum378 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145631) =
      [(71793, 2), (71794, 2), (71795, 2)])

/-- Fully split scalar CSR row 145632, above 908603. -/
theorem row_145632 : ordinaryPi (FullData.A.row (145632 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 908603) := ⟨Elkies28.K28Z024.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145632 : Fin 149155) 908603
    Elkies28.K28Z024.datum384.translatedRoot Elkies28.K28Z024.datum385.translatedRoot Elkies28.K28Z024.datum386.translatedRoot
    Elkies28.K28Z024.datum384.exponent Elkies28.K28Z024.datum385.exponent Elkies28.K28Z024.datum386.exponent
    Elkies28.K28Z024.datum384.root Elkies28.K28Z024.datum385.root Elkies28.K28Z024.datum386.root
    71801 71802 71803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum384 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum384 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum384 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum385 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum385 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum385 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum386 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum386 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum386 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145632) =
      [(71801, 2), (71802, 2), (71803, 2)])

/-- Fully split scalar CSR row 145633, above 908671. -/
theorem row_145633 : ordinaryPi (FullData.A.row (145633 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 908671) := ⟨Elkies28.K28Z024.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145633 : Fin 149155) 908671
    Elkies28.K28Z024.datum390.translatedRoot Elkies28.K28Z024.datum391.translatedRoot Elkies28.K28Z024.datum392.translatedRoot
    Elkies28.K28Z024.datum390.exponent Elkies28.K28Z024.datum391.exponent Elkies28.K28Z024.datum392.exponent
    Elkies28.K28Z024.datum390.root Elkies28.K28Z024.datum391.root Elkies28.K28Z024.datum392.root
    71807 71808 71809
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum390 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum390 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum390 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum391 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum391 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum391 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum392 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum392 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum392 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71809, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145633) =
      [(71807, 2), (71808, 2), (71809, 2)])

/-- Fully split scalar CSR row 145634, above 908723. -/
theorem row_145634 : ordinaryPi (FullData.A.row (145634 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 908723) := ⟨Elkies28.K28Z024.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145634 : Fin 149155) 908723
    Elkies28.K28Z024.datum394.translatedRoot Elkies28.K28Z024.datum395.translatedRoot Elkies28.K28Z024.datum396.translatedRoot
    Elkies28.K28Z024.datum394.exponent Elkies28.K28Z024.datum395.exponent Elkies28.K28Z024.datum396.exponent
    Elkies28.K28Z024.datum394.root Elkies28.K28Z024.datum395.root Elkies28.K28Z024.datum396.root
    71811 71812 71813
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum394 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum394 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum394 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum395 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum395 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum395 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum396 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum396 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum396 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71813, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145634) =
      [(71811, 2), (71812, 2), (71813, 2)])

/-- Fully split scalar CSR row 145635, above 908879. -/
theorem row_145635 : ordinaryPi (FullData.A.row (145635 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 908879) := ⟨Elkies28.K28Z024.datum409.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145635 : Fin 149155) 908879
    Elkies28.K28Z024.datum409.translatedRoot Elkies28.K28Z024.datum410.translatedRoot Elkies28.K28Z024.datum411.translatedRoot
    Elkies28.K28Z024.datum409.exponent Elkies28.K28Z024.datum410.exponent Elkies28.K28Z024.datum411.exponent
    Elkies28.K28Z024.datum409.root Elkies28.K28Z024.datum410.root Elkies28.K28Z024.datum411.root
    71826 71827 71828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum409 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum409 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum409 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum410 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum410 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum410 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum411 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum411 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum411 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145635) =
      [(71826, 2), (71827, 2), (71828, 2)])

/-- Fully split scalar CSR row 145636, above 908927. -/
theorem row_145636 : ordinaryPi (FullData.A.row (145636 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 908927) := ⟨Elkies28.K28Z024.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145636 : Fin 149155) 908927
    Elkies28.K28Z024.datum415.translatedRoot Elkies28.K28Z024.datum416.translatedRoot Elkies28.K28Z024.datum417.translatedRoot
    Elkies28.K28Z024.datum415.exponent Elkies28.K28Z024.datum416.exponent Elkies28.K28Z024.datum417.exponent
    Elkies28.K28Z024.datum415.root Elkies28.K28Z024.datum416.root Elkies28.K28Z024.datum417.root
    71832 71833 71834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum415 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum415 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum415 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum416 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum416 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum416 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum417 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum417 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum417 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145636) =
      [(71832, 2), (71833, 2), (71834, 2)])

/-- Fully split scalar CSR row 145637, above 908959. -/
theorem row_145637 : ordinaryPi (FullData.A.row (145637 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 908959) := ⟨Elkies28.K28Z024.datum418.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145637 : Fin 149155) 908959
    Elkies28.K28Z024.datum418.translatedRoot Elkies28.K28Z024.datum419.translatedRoot Elkies28.K28Z024.datum420.translatedRoot
    Elkies28.K28Z024.datum418.exponent Elkies28.K28Z024.datum419.exponent Elkies28.K28Z024.datum420.exponent
    Elkies28.K28Z024.datum418.root Elkies28.K28Z024.datum419.root Elkies28.K28Z024.datum420.root
    71835 71836 71837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum418 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum418 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum418 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum419 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum419 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum419 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum420 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum420 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum420 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145637) =
      [(71835, 2), (71836, 2), (71837, 2)])

/-- Fully split scalar CSR row 145638, above 909133. -/
theorem row_145638 : ordinaryPi (FullData.A.row (145638 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909133) := ⟨Elkies28.K28Z024.datum429.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145638 : Fin 149155) 909133
    Elkies28.K28Z024.datum429.translatedRoot Elkies28.K28Z024.datum430.translatedRoot Elkies28.K28Z024.datum431.translatedRoot
    Elkies28.K28Z024.datum429.exponent Elkies28.K28Z024.datum430.exponent Elkies28.K28Z024.datum431.exponent
    Elkies28.K28Z024.datum429.root Elkies28.K28Z024.datum430.root Elkies28.K28Z024.datum431.root
    71846 71847 71848
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum429 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum429 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum429 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum430 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum430 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum430 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum431 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum431 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum431 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71848, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145638) =
      [(71846, 2), (71847, 2), (71848, 2)])

/-- Fully split scalar CSR row 145639, above 909151. -/
theorem row_145639 : ordinaryPi (FullData.A.row (145639 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909151) := ⟨Elkies28.K28Z024.datum432.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145639 : Fin 149155) 909151
    Elkies28.K28Z024.datum432.translatedRoot Elkies28.K28Z024.datum433.translatedRoot Elkies28.K28Z024.datum434.translatedRoot
    Elkies28.K28Z024.datum432.exponent Elkies28.K28Z024.datum433.exponent Elkies28.K28Z024.datum434.exponent
    Elkies28.K28Z024.datum432.root Elkies28.K28Z024.datum433.root Elkies28.K28Z024.datum434.root
    71849 71850 71851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum432 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum432 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum432 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum433 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum433 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum433 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum434 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum434 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum434 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145639) =
      [(71849, 2), (71850, 2), (71851, 2)])

/-- Fully split scalar CSR row 145640, above 909217. -/
theorem row_145640 : ordinaryPi (FullData.A.row (145640 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909217) := ⟨Elkies28.K28Z024.datum435.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145640 : Fin 149155) 909217
    Elkies28.K28Z024.datum435.translatedRoot Elkies28.K28Z024.datum436.translatedRoot Elkies28.K28Z024.datum437.translatedRoot
    Elkies28.K28Z024.datum435.exponent Elkies28.K28Z024.datum436.exponent Elkies28.K28Z024.datum437.exponent
    Elkies28.K28Z024.datum435.root Elkies28.K28Z024.datum436.root Elkies28.K28Z024.datum437.root
    71852 71853 71854
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum435 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum435 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum435 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum436 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum436 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum436 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum437 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum437 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum437 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71854, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145640) =
      [(71852, 2), (71853, 2), (71854, 2)])

/-- Fully split scalar CSR row 145641, above 909253. -/
theorem row_145641 : ordinaryPi (FullData.A.row (145641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909253) := ⟨Elkies28.K28Z024.datum440.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145641 : Fin 149155) 909253
    Elkies28.K28Z024.datum440.translatedRoot Elkies28.K28Z024.datum441.translatedRoot Elkies28.K28Z024.datum442.translatedRoot
    Elkies28.K28Z024.datum440.exponent Elkies28.K28Z024.datum441.exponent Elkies28.K28Z024.datum442.exponent
    Elkies28.K28Z024.datum440.root Elkies28.K28Z024.datum441.root Elkies28.K28Z024.datum442.root
    71857 71858 71859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum440 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum440 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum440 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum441 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum441 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum441 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum442 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum442 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum442 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145641) =
      [(71857, 2), (71858, 2), (71859, 2)])

/-- Fully split scalar CSR row 145642, above 909287. -/
theorem row_145642 : ordinaryPi (FullData.A.row (145642 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909287) := ⟨Elkies28.K28Z024.datum444.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145642 : Fin 149155) 909287
    Elkies28.K28Z024.datum444.translatedRoot Elkies28.K28Z024.datum445.translatedRoot Elkies28.K28Z024.datum446.translatedRoot
    Elkies28.K28Z024.datum444.exponent Elkies28.K28Z024.datum445.exponent Elkies28.K28Z024.datum446.exponent
    Elkies28.K28Z024.datum444.root Elkies28.K28Z024.datum445.root Elkies28.K28Z024.datum446.root
    71861 71862 71863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum444 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum444 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum444 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum445 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum445 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum445 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum446 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum446 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum446 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145642) =
      [(71861, 2), (71862, 2), (71863, 2)])

/-- Fully split scalar CSR row 145643, above 909329. -/
theorem row_145643 : ordinaryPi (FullData.A.row (145643 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909329) := ⟨Elkies28.K28Z024.datum452.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145643 : Fin 149155) 909329
    Elkies28.K28Z024.datum452.translatedRoot Elkies28.K28Z024.datum453.translatedRoot Elkies28.K28Z024.datum454.translatedRoot
    Elkies28.K28Z024.datum452.exponent Elkies28.K28Z024.datum453.exponent Elkies28.K28Z024.datum454.exponent
    Elkies28.K28Z024.datum452.root Elkies28.K28Z024.datum453.root Elkies28.K28Z024.datum454.root
    71869 71870 71871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum452 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum452 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum452 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum453 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum453 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum453 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum454 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum454 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum454 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145643) =
      [(71869, 2), (71870, 2), (71871, 2)])

/-- Fully split scalar CSR row 145644, above 909379. -/
theorem row_145644 : ordinaryPi (FullData.A.row (145644 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909379) := ⟨Elkies28.K28Z024.datum455.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145644 : Fin 149155) 909379
    Elkies28.K28Z024.datum455.translatedRoot Elkies28.K28Z024.datum456.translatedRoot Elkies28.K28Z024.datum457.translatedRoot
    Elkies28.K28Z024.datum455.exponent Elkies28.K28Z024.datum456.exponent Elkies28.K28Z024.datum457.exponent
    Elkies28.K28Z024.datum455.root Elkies28.K28Z024.datum456.root Elkies28.K28Z024.datum457.root
    71872 71873 71874
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum455 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum455 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum455 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum456 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum456 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum456 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum457 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum457 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum457 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71874, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145644) =
      [(71872, 2), (71873, 2), (71874, 2)])

/-- Fully split scalar CSR row 145645, above 909383. -/
theorem row_145645 : ordinaryPi (FullData.A.row (145645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909383) := ⟨Elkies28.K28Z024.datum458.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145645 : Fin 149155) 909383
    Elkies28.K28Z024.datum458.translatedRoot Elkies28.K28Z024.datum459.translatedRoot Elkies28.K28Z024.datum460.translatedRoot
    Elkies28.K28Z024.datum458.exponent Elkies28.K28Z024.datum459.exponent Elkies28.K28Z024.datum460.exponent
    Elkies28.K28Z024.datum458.root Elkies28.K28Z024.datum459.root Elkies28.K28Z024.datum460.root
    71875 71876 71877
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum458 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum458 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum458 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum459 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum459 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum459 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum460 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum460 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum460 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71877, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145645) =
      [(71875, 2), (71876, 2), (71877, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
