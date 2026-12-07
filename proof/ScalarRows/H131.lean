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
/-- Fully split scalar CSR row 146746, above 998513. -/
theorem row_146746 : ordinaryPi (FullData.A.row (146746 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 998513) := ⟨Elkies28.K28Z030.datum954.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146746 : Fin 149155) 998513
    Elkies28.K28Z030.datum954.translatedRoot Elkies28.K28Z030.datum955.translatedRoot Elkies28.K28Z030.datum956.translatedRoot
    Elkies28.K28Z030.datum954.exponent Elkies28.K28Z030.datum955.exponent Elkies28.K28Z030.datum956.exponent
    Elkies28.K28Z030.datum954.root Elkies28.K28Z030.datum955.root Elkies28.K28Z030.datum956.root
    78371 78372 78373
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum954 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum954 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum954 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum955 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum955 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum955 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum956 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum956 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum956 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78373, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146746) =
      [(78371, 2), (78372, 2), (78373, 2)])

/-- Fully split scalar CSR row 146747, above 998737. -/
theorem row_146747 : ordinaryPi (FullData.A.row (146747 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 998737) := ⟨Elkies28.K28Z030.datum968.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146747 : Fin 149155) 998737
    Elkies28.K28Z030.datum968.translatedRoot Elkies28.K28Z030.datum969.translatedRoot Elkies28.K28Z030.datum970.translatedRoot
    Elkies28.K28Z030.datum968.exponent Elkies28.K28Z030.datum969.exponent Elkies28.K28Z030.datum970.exponent
    Elkies28.K28Z030.datum968.root Elkies28.K28Z030.datum969.root Elkies28.K28Z030.datum970.root
    78385 78386 78387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum968 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum968 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum968 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum969 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum969 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum969 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum970 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum970 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum970 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146747) =
      [(78385, 2), (78386, 2), (78387, 2)])

/-- Fully split scalar CSR row 146748, above 998759. -/
theorem row_146748 : ordinaryPi (FullData.A.row (146748 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 998759) := ⟨Elkies28.K28Z030.datum972.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146748 : Fin 149155) 998759
    Elkies28.K28Z030.datum972.translatedRoot Elkies28.K28Z030.datum973.translatedRoot Elkies28.K28Z030.datum974.translatedRoot
    Elkies28.K28Z030.datum972.exponent Elkies28.K28Z030.datum973.exponent Elkies28.K28Z030.datum974.exponent
    Elkies28.K28Z030.datum972.root Elkies28.K28Z030.datum973.root Elkies28.K28Z030.datum974.root
    78389 78390 78391
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum972 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum972 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum972 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum973 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum973 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum973 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum974 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum974 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum974 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78391, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146748) =
      [(78389, 2), (78390, 2), (78391, 2)])

/-- Fully split scalar CSR row 146749, above 998779. -/
theorem row_146749 : ordinaryPi (FullData.A.row (146749 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 998779) := ⟨Elkies28.K28Z030.datum975.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146749 : Fin 149155) 998779
    Elkies28.K28Z030.datum975.translatedRoot Elkies28.K28Z030.datum976.translatedRoot Elkies28.K28Z030.datum977.translatedRoot
    Elkies28.K28Z030.datum975.exponent Elkies28.K28Z030.datum976.exponent Elkies28.K28Z030.datum977.exponent
    Elkies28.K28Z030.datum975.root Elkies28.K28Z030.datum976.root Elkies28.K28Z030.datum977.root
    78392 78393 78394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum975 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum975 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum975 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum976 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum976 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum976 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum977 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum977 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum977 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146749) =
      [(78392, 2), (78393, 2), (78394, 2)])

/-- Fully split scalar CSR row 146750, above 998813. -/
theorem row_146750 : ordinaryPi (FullData.A.row (146750 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 998813) := ⟨Elkies28.K28Z030.datum978.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146750 : Fin 149155) 998813
    Elkies28.K28Z030.datum978.translatedRoot Elkies28.K28Z030.datum979.translatedRoot Elkies28.K28Z030.datum980.translatedRoot
    Elkies28.K28Z030.datum978.exponent Elkies28.K28Z030.datum979.exponent Elkies28.K28Z030.datum980.exponent
    Elkies28.K28Z030.datum978.root Elkies28.K28Z030.datum979.root Elkies28.K28Z030.datum980.root
    78395 78396 78397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum978 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum978 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum978 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum979 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum979 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum979 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum980 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum980 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum980 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146750) =
      [(78395, 2), (78396, 2), (78397, 2)])

/-- Fully split scalar CSR row 146751, above 998839. -/
theorem row_146751 : ordinaryPi (FullData.A.row (146751 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 998839) := ⟨Elkies28.K28Z030.datum981.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146751 : Fin 149155) 998839
    Elkies28.K28Z030.datum981.translatedRoot Elkies28.K28Z030.datum982.translatedRoot Elkies28.K28Z030.datum983.translatedRoot
    Elkies28.K28Z030.datum981.exponent Elkies28.K28Z030.datum982.exponent Elkies28.K28Z030.datum983.exponent
    Elkies28.K28Z030.datum981.root Elkies28.K28Z030.datum982.root Elkies28.K28Z030.datum983.root
    78398 78399 78400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum981 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum981 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum981 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum982 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum982 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum982 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum983 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum983 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum983 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146751) =
      [(78398, 2), (78399, 2), (78400, 2)])

/-- Fully split scalar CSR row 146752, above 998843. -/
theorem row_146752 : ordinaryPi (FullData.A.row (146752 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 998843) := ⟨Elkies28.K28Z030.datum984.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146752 : Fin 149155) 998843
    Elkies28.K28Z030.datum984.translatedRoot Elkies28.K28Z030.datum985.translatedRoot Elkies28.K28Z030.datum986.translatedRoot
    Elkies28.K28Z030.datum984.exponent Elkies28.K28Z030.datum985.exponent Elkies28.K28Z030.datum986.exponent
    Elkies28.K28Z030.datum984.root Elkies28.K28Z030.datum985.root Elkies28.K28Z030.datum986.root
    78401 78402 78403
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum984 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum984 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum984 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum985 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum985 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum985 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum986 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum986 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum986 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78403, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146752) =
      [(78401, 2), (78402, 2), (78403, 2)])

/-- Fully split scalar CSR row 146753, above 998917. -/
theorem row_146753 : ordinaryPi (FullData.A.row (146753 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 998917) := ⟨Elkies28.K28Z030.datum988.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146753 : Fin 149155) 998917
    Elkies28.K28Z030.datum988.translatedRoot Elkies28.K28Z030.datum989.translatedRoot Elkies28.K28Z030.datum990.translatedRoot
    Elkies28.K28Z030.datum988.exponent Elkies28.K28Z030.datum989.exponent Elkies28.K28Z030.datum990.exponent
    Elkies28.K28Z030.datum988.root Elkies28.K28Z030.datum989.root Elkies28.K28Z030.datum990.root
    78405 78406 78407
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum988 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum988 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum988 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum989 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum989 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum989 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum990 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum990 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum990 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78407, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146753) =
      [(78405, 2), (78406, 2), (78407, 2)])

/-- Fully split scalar CSR row 146754, above 998957. -/
theorem row_146754 : ordinaryPi (FullData.A.row (146754 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 998957) := ⟨Elkies28.K28Z030.datum995.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146754 : Fin 149155) 998957
    Elkies28.K28Z030.datum995.translatedRoot Elkies28.K28Z030.datum996.translatedRoot Elkies28.K28Z030.datum997.translatedRoot
    Elkies28.K28Z030.datum995.exponent Elkies28.K28Z030.datum996.exponent Elkies28.K28Z030.datum997.exponent
    Elkies28.K28Z030.datum995.root Elkies28.K28Z030.datum996.root Elkies28.K28Z030.datum997.root
    78412 78413 78414
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum995 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum995 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum995 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum996 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum996 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum996 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum997 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum997 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum997 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78414, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146754) =
      [(78412, 2), (78413, 2), (78414, 2)])

/-- Fully split scalar CSR row 146755, above 999007. -/
theorem row_146755 : ordinaryPi (FullData.A.row (146755 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 999007) := ⟨Elkies28.K28Z031.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146755 : Fin 149155) 999007
    Elkies28.K28Z031.datum000.translatedRoot Elkies28.K28Z031.datum001.translatedRoot Elkies28.K28Z031.datum002.translatedRoot
    Elkies28.K28Z031.datum000.exponent Elkies28.K28Z031.datum001.exponent Elkies28.K28Z031.datum002.exponent
    Elkies28.K28Z031.datum000.root Elkies28.K28Z031.datum001.root Elkies28.K28Z031.datum002.root
    78417 78418 78419
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum000 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum000 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum000 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum001 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum001 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum001 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum002 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum002 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum002 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78419, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146755) =
      [(78417, 2), (78418, 2), (78419, 2)])

/-- Fully split scalar CSR row 146756, above 999043. -/
theorem row_146756 : ordinaryPi (FullData.A.row (146756 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 999043) := ⟨Elkies28.K28Z031.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146756 : Fin 149155) 999043
    Elkies28.K28Z031.datum003.translatedRoot Elkies28.K28Z031.datum004.translatedRoot Elkies28.K28Z031.datum005.translatedRoot
    Elkies28.K28Z031.datum003.exponent Elkies28.K28Z031.datum004.exponent Elkies28.K28Z031.datum005.exponent
    Elkies28.K28Z031.datum003.root Elkies28.K28Z031.datum004.root Elkies28.K28Z031.datum005.root
    78420 78421 78422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum003 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum003 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum003 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum004 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum004 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum004 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum005 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum005 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum005 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146756) =
      [(78420, 2), (78421, 2), (78422, 2)])

/-- Fully split scalar CSR row 146757, above 999091. -/
theorem row_146757 : ordinaryPi (FullData.A.row (146757 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 999091) := ⟨Elkies28.K28Z031.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146757 : Fin 149155) 999091
    Elkies28.K28Z031.datum008.translatedRoot Elkies28.K28Z031.datum009.translatedRoot Elkies28.K28Z031.datum010.translatedRoot
    Elkies28.K28Z031.datum008.exponent Elkies28.K28Z031.datum009.exponent Elkies28.K28Z031.datum010.exponent
    Elkies28.K28Z031.datum008.root Elkies28.K28Z031.datum009.root Elkies28.K28Z031.datum010.root
    78425 78426 78427
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum008 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum008 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum008 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum009 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum009 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum009 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum010 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum010 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum010 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78427, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146757) =
      [(78425, 2), (78426, 2), (78427, 2)])

/-- Fully split scalar CSR row 146758, above 999101. -/
theorem row_146758 : ordinaryPi (FullData.A.row (146758 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 999101) := ⟨Elkies28.K28Z031.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146758 : Fin 149155) 999101
    Elkies28.K28Z031.datum011.translatedRoot Elkies28.K28Z031.datum012.translatedRoot Elkies28.K28Z031.datum013.translatedRoot
    Elkies28.K28Z031.datum011.exponent Elkies28.K28Z031.datum012.exponent Elkies28.K28Z031.datum013.exponent
    Elkies28.K28Z031.datum011.root Elkies28.K28Z031.datum012.root Elkies28.K28Z031.datum013.root
    78428 78429 78430
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum011 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum011 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum011 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum012 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum012 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum012 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum013 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum013 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum013 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78430, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146758) =
      [(78428, 2), (78429, 2), (78430, 2)])

/-- Fully split scalar CSR row 146759, above 999181. -/
theorem row_146759 : ordinaryPi (FullData.A.row (146759 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 999181) := ⟨Elkies28.K28Z031.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146759 : Fin 149155) 999181
    Elkies28.K28Z031.datum017.translatedRoot Elkies28.K28Z031.datum018.translatedRoot Elkies28.K28Z031.datum019.translatedRoot
    Elkies28.K28Z031.datum017.exponent Elkies28.K28Z031.datum018.exponent Elkies28.K28Z031.datum019.exponent
    Elkies28.K28Z031.datum017.root Elkies28.K28Z031.datum018.root Elkies28.K28Z031.datum019.root
    78434 78435 78436
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum017 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum017 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum017 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum018 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum018 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum018 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum019 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum019 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum019 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78436, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146759) =
      [(78434, 2), (78435, 2), (78436, 2)])

/-- Fully split scalar CSR row 146760, above 999221. -/
theorem row_146760 : ordinaryPi (FullData.A.row (146760 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 999221) := ⟨Elkies28.K28Z031.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146760 : Fin 149155) 999221
    Elkies28.K28Z031.datum021.translatedRoot Elkies28.K28Z031.datum022.translatedRoot Elkies28.K28Z031.datum023.translatedRoot
    Elkies28.K28Z031.datum021.exponent Elkies28.K28Z031.datum022.exponent Elkies28.K28Z031.datum023.exponent
    Elkies28.K28Z031.datum021.root Elkies28.K28Z031.datum022.root Elkies28.K28Z031.datum023.root
    78438 78439 78440
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum021 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum021 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum021 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum022 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum022 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum022 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum023 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum023 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum023 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78440, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146760) =
      [(78438, 2), (78439, 2), (78440, 2)])

/-- Fully split scalar CSR row 146761, above 999307. -/
theorem row_146761 : ordinaryPi (FullData.A.row (146761 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 999307) := ⟨Elkies28.K28Z031.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146761 : Fin 149155) 999307
    Elkies28.K28Z031.datum024.translatedRoot Elkies28.K28Z031.datum025.translatedRoot Elkies28.K28Z031.datum026.translatedRoot
    Elkies28.K28Z031.datum024.exponent Elkies28.K28Z031.datum025.exponent Elkies28.K28Z031.datum026.exponent
    Elkies28.K28Z031.datum024.root Elkies28.K28Z031.datum025.root Elkies28.K28Z031.datum026.root
    78441 78442 78443
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum024 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum024 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum024 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum025 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum025 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum025 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum026 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum026 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum026 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78443, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146761) =
      [(78441, 2), (78442, 2), (78443, 2)])

/-- Fully split scalar CSR row 146762, above 999541. -/
theorem row_146762 : ordinaryPi (FullData.A.row (146762 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 999541) := ⟨Elkies28.K28Z031.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146762 : Fin 149155) 999541
    Elkies28.K28Z031.datum036.translatedRoot Elkies28.K28Z031.datum037.translatedRoot Elkies28.K28Z031.datum038.translatedRoot
    Elkies28.K28Z031.datum036.exponent Elkies28.K28Z031.datum037.exponent Elkies28.K28Z031.datum038.exponent
    Elkies28.K28Z031.datum036.root Elkies28.K28Z031.datum037.root Elkies28.K28Z031.datum038.root
    78453 78454 78455
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum036 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum036 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum036 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum037 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum037 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum037 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum038 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum038 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum038 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78455, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146762) =
      [(78453, 2), (78454, 2), (78455, 2)])

/-- Fully split scalar CSR row 146763, above 999563. -/
theorem row_146763 : ordinaryPi (FullData.A.row (146763 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 999563) := ⟨Elkies28.K28Z031.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146763 : Fin 149155) 999563
    Elkies28.K28Z031.datum040.translatedRoot Elkies28.K28Z031.datum041.translatedRoot Elkies28.K28Z031.datum042.translatedRoot
    Elkies28.K28Z031.datum040.exponent Elkies28.K28Z031.datum041.exponent Elkies28.K28Z031.datum042.exponent
    Elkies28.K28Z031.datum040.root Elkies28.K28Z031.datum041.root Elkies28.K28Z031.datum042.root
    78457 78458 78459
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum040 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum040 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum040 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum041 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum041 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum041 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum042 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum042 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum042 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78459, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146763) =
      [(78457, 2), (78458, 2), (78459, 2)])

/-- Fully split scalar CSR row 146764, above 999611. -/
theorem row_146764 : ordinaryPi (FullData.A.row (146764 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 999611) := ⟨Elkies28.K28Z031.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146764 : Fin 149155) 999611
    Elkies28.K28Z031.datum043.translatedRoot Elkies28.K28Z031.datum044.translatedRoot Elkies28.K28Z031.datum045.translatedRoot
    Elkies28.K28Z031.datum043.exponent Elkies28.K28Z031.datum044.exponent Elkies28.K28Z031.datum045.exponent
    Elkies28.K28Z031.datum043.root Elkies28.K28Z031.datum044.root Elkies28.K28Z031.datum045.root
    78460 78461 78462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum043 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum043 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum043 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum044 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum044 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum044 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum045 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum045 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum045 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146764) =
      [(78460, 2), (78461, 2), (78462, 2)])

/-- Fully split scalar CSR row 146765, above 999773. -/
theorem row_146765 : ordinaryPi (FullData.A.row (146765 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 999773) := ⟨Elkies28.K28Z031.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146765 : Fin 149155) 999773
    Elkies28.K28Z031.datum053.translatedRoot Elkies28.K28Z031.datum054.translatedRoot Elkies28.K28Z031.datum055.translatedRoot
    Elkies28.K28Z031.datum053.exponent Elkies28.K28Z031.datum054.exponent Elkies28.K28Z031.datum055.exponent
    Elkies28.K28Z031.datum053.root Elkies28.K28Z031.datum054.root Elkies28.K28Z031.datum055.root
    78470 78471 78472
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum053 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum053 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum053 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum054 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum054 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum054 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum055 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum055 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum055 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78472, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146765) =
      [(78470, 2), (78471, 2), (78472, 2)])

/-- Fully split scalar CSR row 146766, above 1000099. -/
theorem row_146766 : ordinaryPi (FullData.A.row (146766 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1000099) := ⟨Elkies28.K28Z031.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146766 : Fin 149155) 1000099
    Elkies28.K28Z031.datum064.translatedRoot Elkies28.K28Z031.datum065.translatedRoot Elkies28.K28Z031.datum066.translatedRoot
    Elkies28.K28Z031.datum064.exponent Elkies28.K28Z031.datum065.exponent Elkies28.K28Z031.datum066.exponent
    Elkies28.K28Z031.datum064.root Elkies28.K28Z031.datum065.root Elkies28.K28Z031.datum066.root
    78481 78482 78483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum064 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum064 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum064 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum065 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum065 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum065 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum066 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum066 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum066 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146766) =
      [(78481, 2), (78482, 2), (78483, 2)])

/-- Fully split scalar CSR row 146767, above 1000193. -/
theorem row_146767 : ordinaryPi (FullData.A.row (146767 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1000193) := ⟨Elkies28.K28Z031.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146767 : Fin 149155) 1000193
    Elkies28.K28Z031.datum071.translatedRoot Elkies28.K28Z031.datum072.translatedRoot Elkies28.K28Z031.datum073.translatedRoot
    Elkies28.K28Z031.datum071.exponent Elkies28.K28Z031.datum072.exponent Elkies28.K28Z031.datum073.exponent
    Elkies28.K28Z031.datum071.root Elkies28.K28Z031.datum072.root Elkies28.K28Z031.datum073.root
    78488 78489 78490
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum071 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum071 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum071 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum072 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum072 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum072 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum073 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum073 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum073 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78490, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146767) =
      [(78488, 2), (78489, 2), (78490, 2)])

/-- Fully split scalar CSR row 146768, above 1000249. -/
theorem row_146768 : ordinaryPi (FullData.A.row (146768 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1000249) := ⟨Elkies28.K28Z031.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146768 : Fin 149155) 1000249
    Elkies28.K28Z031.datum078.translatedRoot Elkies28.K28Z031.datum079.translatedRoot Elkies28.K28Z031.datum080.translatedRoot
    Elkies28.K28Z031.datum078.exponent Elkies28.K28Z031.datum079.exponent Elkies28.K28Z031.datum080.exponent
    Elkies28.K28Z031.datum078.root Elkies28.K28Z031.datum079.root Elkies28.K28Z031.datum080.root
    78495 78496 78497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum078 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum078 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum078 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum079 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum079 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum079 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum080 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum080 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum080 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146768) =
      [(78495, 2), (78496, 2), (78497, 2)])

/-- Fully split scalar CSR row 146769, above 1000333. -/
theorem row_146769 : ordinaryPi (FullData.A.row (146769 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1000333) := ⟨Elkies28.K28Z031.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146769 : Fin 149155) 1000333
    Elkies28.K28Z031.datum084.translatedRoot Elkies28.K28Z031.datum085.translatedRoot Elkies28.K28Z031.datum086.translatedRoot
    Elkies28.K28Z031.datum084.exponent Elkies28.K28Z031.datum085.exponent Elkies28.K28Z031.datum086.exponent
    Elkies28.K28Z031.datum084.root Elkies28.K28Z031.datum085.root Elkies28.K28Z031.datum086.root
    78501 78502 78503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum084 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum084 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum084 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum085 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum085 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum085 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum086 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum086 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum086 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146769) =
      [(78501, 2), (78502, 2), (78503, 2)])

/-- Fully split scalar CSR row 146770, above 1000397. -/
theorem row_146770 : ordinaryPi (FullData.A.row (146770 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1000397) := ⟨Elkies28.K28Z031.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146770 : Fin 149155) 1000397
    Elkies28.K28Z031.datum089.translatedRoot Elkies28.K28Z031.datum090.translatedRoot Elkies28.K28Z031.datum091.translatedRoot
    Elkies28.K28Z031.datum089.exponent Elkies28.K28Z031.datum090.exponent Elkies28.K28Z031.datum091.exponent
    Elkies28.K28Z031.datum089.root Elkies28.K28Z031.datum090.root Elkies28.K28Z031.datum091.root
    78506 78507 78508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum089 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum089 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum089 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum090 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum090 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum090 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum091 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum091 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum091 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146770) =
      [(78506, 2), (78507, 2), (78508, 2)])

/-- Fully split scalar CSR row 146771, above 1000793. -/
theorem row_146771 : ordinaryPi (FullData.A.row (146771 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1000793) := ⟨Elkies28.K28Z031.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146771 : Fin 149155) 1000793
    Elkies28.K28Z031.datum107.translatedRoot Elkies28.K28Z031.datum108.translatedRoot Elkies28.K28Z031.datum109.translatedRoot
    Elkies28.K28Z031.datum107.exponent Elkies28.K28Z031.datum108.exponent Elkies28.K28Z031.datum109.exponent
    Elkies28.K28Z031.datum107.root Elkies28.K28Z031.datum108.root Elkies28.K28Z031.datum109.root
    78524 78525 78526
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum107 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum107 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum107 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum108 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum108 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum108 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum109 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum109 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum109 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78526, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146771) =
      [(78524, 2), (78525, 2), (78526, 2)])

/-- Fully split scalar CSR row 146772, above 1000849. -/
theorem row_146772 : ordinaryPi (FullData.A.row (146772 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1000849) := ⟨Elkies28.K28Z031.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146772 : Fin 149155) 1000849
    Elkies28.K28Z031.datum112.translatedRoot Elkies28.K28Z031.datum113.translatedRoot Elkies28.K28Z031.datum114.translatedRoot
    Elkies28.K28Z031.datum112.exponent Elkies28.K28Z031.datum113.exponent Elkies28.K28Z031.datum114.exponent
    Elkies28.K28Z031.datum112.root Elkies28.K28Z031.datum113.root Elkies28.K28Z031.datum114.root
    78529 78530 78531
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum112 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum112 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum112 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum113 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum113 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum113 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum114 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum114 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum114 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78531, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146772) =
      [(78529, 2), (78530, 2), (78531, 2)])

/-- Fully split scalar CSR row 146773, above 1000859. -/
theorem row_146773 : ordinaryPi (FullData.A.row (146773 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1000859) := ⟨Elkies28.K28Z031.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146773 : Fin 149155) 1000859
    Elkies28.K28Z031.datum115.translatedRoot Elkies28.K28Z031.datum116.translatedRoot Elkies28.K28Z031.datum117.translatedRoot
    Elkies28.K28Z031.datum115.exponent Elkies28.K28Z031.datum116.exponent Elkies28.K28Z031.datum117.exponent
    Elkies28.K28Z031.datum115.root Elkies28.K28Z031.datum116.root Elkies28.K28Z031.datum117.root
    78532 78533 78534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum115 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum115 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum115 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum116 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum116 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum116 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum117 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum117 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum117 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146773) =
      [(78532, 2), (78533, 2), (78534, 2)])

/-- Fully split scalar CSR row 146774, above 1001003. -/
theorem row_146774 : ordinaryPi (FullData.A.row (146774 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001003) := ⟨Elkies28.K28Z031.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146774 : Fin 149155) 1001003
    Elkies28.K28Z031.datum124.translatedRoot Elkies28.K28Z031.datum125.translatedRoot Elkies28.K28Z031.datum126.translatedRoot
    Elkies28.K28Z031.datum124.exponent Elkies28.K28Z031.datum125.exponent Elkies28.K28Z031.datum126.exponent
    Elkies28.K28Z031.datum124.root Elkies28.K28Z031.datum125.root Elkies28.K28Z031.datum126.root
    78541 78542 78543
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum124 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum124 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum124 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum125 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum125 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum125 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum126 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum126 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum126 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78543, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146774) =
      [(78541, 2), (78542, 2), (78543, 2)])

/-- Fully split scalar CSR row 146775, above 1001087. -/
theorem row_146775 : ordinaryPi (FullData.A.row (146775 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001087) := ⟨Elkies28.K28Z031.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146775 : Fin 149155) 1001087
    Elkies28.K28Z031.datum130.translatedRoot Elkies28.K28Z031.datum131.translatedRoot Elkies28.K28Z031.datum132.translatedRoot
    Elkies28.K28Z031.datum130.exponent Elkies28.K28Z031.datum131.exponent Elkies28.K28Z031.datum132.exponent
    Elkies28.K28Z031.datum130.root Elkies28.K28Z031.datum131.root Elkies28.K28Z031.datum132.root
    78547 78548 78549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum130 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum130 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum130 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum131 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum131 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum131 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum132 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum132 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum132 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146775) =
      [(78547, 2), (78548, 2), (78549, 2)])

/-- Fully split scalar CSR row 146776, above 1001153. -/
theorem row_146776 : ordinaryPi (FullData.A.row (146776 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001153) := ⟨Elkies28.K28Z031.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146776 : Fin 149155) 1001153
    Elkies28.K28Z031.datum134.translatedRoot Elkies28.K28Z031.datum135.translatedRoot Elkies28.K28Z031.datum136.translatedRoot
    Elkies28.K28Z031.datum134.exponent Elkies28.K28Z031.datum135.exponent Elkies28.K28Z031.datum136.exponent
    Elkies28.K28Z031.datum134.root Elkies28.K28Z031.datum135.root Elkies28.K28Z031.datum136.root
    78551 78552 78553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum134 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum134 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum134 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum135 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum135 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum135 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum136 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum136 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum136 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146776) =
      [(78551, 2), (78552, 2), (78553, 2)])

/-- Fully split scalar CSR row 146777, above 1001197. -/
theorem row_146777 : ordinaryPi (FullData.A.row (146777 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001197) := ⟨Elkies28.K28Z031.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146777 : Fin 149155) 1001197
    Elkies28.K28Z031.datum140.translatedRoot Elkies28.K28Z031.datum141.translatedRoot Elkies28.K28Z031.datum142.translatedRoot
    Elkies28.K28Z031.datum140.exponent Elkies28.K28Z031.datum141.exponent Elkies28.K28Z031.datum142.exponent
    Elkies28.K28Z031.datum140.root Elkies28.K28Z031.datum141.root Elkies28.K28Z031.datum142.root
    78557 78558 78559
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum140 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum140 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum140 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum141 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum141 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum141 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum142 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum142 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum142 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78559, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146777) =
      [(78557, 2), (78558, 2), (78559, 2)])

/-- Fully split scalar CSR row 146778, above 1001219. -/
theorem row_146778 : ordinaryPi (FullData.A.row (146778 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001219) := ⟨Elkies28.K28Z031.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146778 : Fin 149155) 1001219
    Elkies28.K28Z031.datum143.translatedRoot Elkies28.K28Z031.datum144.translatedRoot Elkies28.K28Z031.datum145.translatedRoot
    Elkies28.K28Z031.datum143.exponent Elkies28.K28Z031.datum144.exponent Elkies28.K28Z031.datum145.exponent
    Elkies28.K28Z031.datum143.root Elkies28.K28Z031.datum144.root Elkies28.K28Z031.datum145.root
    78560 78561 78562
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum143 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum143 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum143 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum144 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum144 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum144 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum145 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum145 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum145 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78562, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146778) =
      [(78560, 2), (78561, 2), (78562, 2)])

/-- Fully split scalar CSR row 146779, above 1001291. -/
theorem row_146779 : ordinaryPi (FullData.A.row (146779 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001291) := ⟨Elkies28.K28Z031.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146779 : Fin 149155) 1001291
    Elkies28.K28Z031.datum146.translatedRoot Elkies28.K28Z031.datum147.translatedRoot Elkies28.K28Z031.datum148.translatedRoot
    Elkies28.K28Z031.datum146.exponent Elkies28.K28Z031.datum147.exponent Elkies28.K28Z031.datum148.exponent
    Elkies28.K28Z031.datum146.root Elkies28.K28Z031.datum147.root Elkies28.K28Z031.datum148.root
    78563 78564 78565
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum146 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum146 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum146 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum147 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum147 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum147 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum148 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum148 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum148 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78565, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146779) =
      [(78563, 2), (78564, 2), (78565, 2)])

/-- Fully split scalar CSR row 146780, above 1001353. -/
theorem row_146780 : ordinaryPi (FullData.A.row (146780 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001353) := ⟨Elkies28.K28Z031.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146780 : Fin 149155) 1001353
    Elkies28.K28Z031.datum154.translatedRoot Elkies28.K28Z031.datum155.translatedRoot Elkies28.K28Z031.datum156.translatedRoot
    Elkies28.K28Z031.datum154.exponent Elkies28.K28Z031.datum155.exponent Elkies28.K28Z031.datum156.exponent
    Elkies28.K28Z031.datum154.root Elkies28.K28Z031.datum155.root Elkies28.K28Z031.datum156.root
    78571 78572 78573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum154 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum154 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum154 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum155 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum155 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum155 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum156 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum156 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum156 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146780) =
      [(78571, 2), (78572, 2), (78573, 2)])

/-- Fully split scalar CSR row 146781, above 1001411. -/
theorem row_146781 : ordinaryPi (FullData.A.row (146781 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001411) := ⟨Elkies28.K28Z031.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146781 : Fin 149155) 1001411
    Elkies28.K28Z031.datum161.translatedRoot Elkies28.K28Z031.datum162.translatedRoot Elkies28.K28Z031.datum163.translatedRoot
    Elkies28.K28Z031.datum161.exponent Elkies28.K28Z031.datum162.exponent Elkies28.K28Z031.datum163.exponent
    Elkies28.K28Z031.datum161.root Elkies28.K28Z031.datum162.root Elkies28.K28Z031.datum163.root
    78578 78579 78580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum161 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum161 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum161 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum162 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum162 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum162 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum163 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum163 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum163 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146781) =
      [(78578, 2), (78579, 2), (78580, 2)])

/-- Fully split scalar CSR row 146782, above 1001491. -/
theorem row_146782 : ordinaryPi (FullData.A.row (146782 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001491) := ⟨Elkies28.K28Z031.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146782 : Fin 149155) 1001491
    Elkies28.K28Z031.datum166.translatedRoot Elkies28.K28Z031.datum167.translatedRoot Elkies28.K28Z031.datum168.translatedRoot
    Elkies28.K28Z031.datum166.exponent Elkies28.K28Z031.datum167.exponent Elkies28.K28Z031.datum168.exponent
    Elkies28.K28Z031.datum166.root Elkies28.K28Z031.datum167.root Elkies28.K28Z031.datum168.root
    78583 78584 78585
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum166 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum166 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum166 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum167 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum167 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum167 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum168 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum168 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum168 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78585, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146782) =
      [(78583, 2), (78584, 2), (78585, 2)])

/-- Fully split scalar CSR row 146783, above 1001551. -/
theorem row_146783 : ordinaryPi (FullData.A.row (146783 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001551) := ⟨Elkies28.K28Z031.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146783 : Fin 149155) 1001551
    Elkies28.K28Z031.datum169.translatedRoot Elkies28.K28Z031.datum170.translatedRoot Elkies28.K28Z031.datum171.translatedRoot
    Elkies28.K28Z031.datum169.exponent Elkies28.K28Z031.datum170.exponent Elkies28.K28Z031.datum171.exponent
    Elkies28.K28Z031.datum169.root Elkies28.K28Z031.datum170.root Elkies28.K28Z031.datum171.root
    78586 78587 78588
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum169 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum169 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum169 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum170 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum170 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum170 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum171 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum171 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum171 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78588, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146783) =
      [(78586, 2), (78587, 2), (78588, 2)])

/-- Fully split scalar CSR row 146784, above 1001587. -/
theorem row_146784 : ordinaryPi (FullData.A.row (146784 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001587) := ⟨Elkies28.K28Z031.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146784 : Fin 149155) 1001587
    Elkies28.K28Z031.datum173.translatedRoot Elkies28.K28Z031.datum174.translatedRoot Elkies28.K28Z031.datum175.translatedRoot
    Elkies28.K28Z031.datum173.exponent Elkies28.K28Z031.datum174.exponent Elkies28.K28Z031.datum175.exponent
    Elkies28.K28Z031.datum173.root Elkies28.K28Z031.datum174.root Elkies28.K28Z031.datum175.root
    78590 78591 78592
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum173 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum173 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum173 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum174 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum174 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum174 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum175 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum175 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum175 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78592, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146784) =
      [(78590, 2), (78591, 2), (78592, 2)])

/-- Fully split scalar CSR row 146785, above 1001593. -/
theorem row_146785 : ordinaryPi (FullData.A.row (146785 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001593) := ⟨Elkies28.K28Z031.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146785 : Fin 149155) 1001593
    Elkies28.K28Z031.datum176.translatedRoot Elkies28.K28Z031.datum177.translatedRoot Elkies28.K28Z031.datum178.translatedRoot
    Elkies28.K28Z031.datum176.exponent Elkies28.K28Z031.datum177.exponent Elkies28.K28Z031.datum178.exponent
    Elkies28.K28Z031.datum176.root Elkies28.K28Z031.datum177.root Elkies28.K28Z031.datum178.root
    78593 78594 78595
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum176 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum176 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum176 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum177 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum177 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum177 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum178 ∈ Elkies28.K28C392.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum178 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum178 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78595, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146785) =
      [(78593, 2), (78594, 2), (78595, 2)])

/-- Fully split scalar CSR row 146786, above 1001683. -/
theorem row_146786 : ordinaryPi (FullData.A.row (146786 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001683) := ⟨Elkies28.K28Z031.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146786 : Fin 149155) 1001683
    Elkies28.K28Z031.datum183.translatedRoot Elkies28.K28Z031.datum184.translatedRoot Elkies28.K28Z031.datum185.translatedRoot
    Elkies28.K28Z031.datum183.exponent Elkies28.K28Z031.datum184.exponent Elkies28.K28Z031.datum185.exponent
    Elkies28.K28Z031.datum183.root Elkies28.K28Z031.datum184.root Elkies28.K28Z031.datum185.root
    78600 78601 78602
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum183 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum183 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum183 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum184 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum184 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum184 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum185 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum185 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum185 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78602, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146786) =
      [(78600, 2), (78601, 2), (78602, 2)])

/-- Fully split scalar CSR row 146787, above 1001743. -/
theorem row_146787 : ordinaryPi (FullData.A.row (146787 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001743) := ⟨Elkies28.K28Z031.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146787 : Fin 149155) 1001743
    Elkies28.K28Z031.datum187.translatedRoot Elkies28.K28Z031.datum188.translatedRoot Elkies28.K28Z031.datum189.translatedRoot
    Elkies28.K28Z031.datum187.exponent Elkies28.K28Z031.datum188.exponent Elkies28.K28Z031.datum189.exponent
    Elkies28.K28Z031.datum187.root Elkies28.K28Z031.datum188.root Elkies28.K28Z031.datum189.root
    78604 78605 78606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum187 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum187 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum187 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum188 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum188 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum188 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum189 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum189 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum189 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146787) =
      [(78604, 2), (78605, 2), (78606, 2)])

/-- Fully split scalar CSR row 146788, above 1001797. -/
theorem row_146788 : ordinaryPi (FullData.A.row (146788 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001797) := ⟨Elkies28.K28Z031.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146788 : Fin 149155) 1001797
    Elkies28.K28Z031.datum191.translatedRoot Elkies28.K28Z031.datum192.translatedRoot Elkies28.K28Z031.datum193.translatedRoot
    Elkies28.K28Z031.datum191.exponent Elkies28.K28Z031.datum192.exponent Elkies28.K28Z031.datum193.exponent
    Elkies28.K28Z031.datum191.root Elkies28.K28Z031.datum192.root Elkies28.K28Z031.datum193.root
    78608 78609 78610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum191 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum191 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum191 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum192 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum192 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum192 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum193 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum193 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum193 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146788) =
      [(78608, 2), (78609, 2), (78610, 2)])

/-- Fully split scalar CSR row 146789, above 1001821. -/
theorem row_146789 : ordinaryPi (FullData.A.row (146789 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001821) := ⟨Elkies28.K28Z031.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146789 : Fin 149155) 1001821
    Elkies28.K28Z031.datum196.translatedRoot Elkies28.K28Z031.datum197.translatedRoot Elkies28.K28Z031.datum198.translatedRoot
    Elkies28.K28Z031.datum196.exponent Elkies28.K28Z031.datum197.exponent Elkies28.K28Z031.datum198.exponent
    Elkies28.K28Z031.datum196.root Elkies28.K28Z031.datum197.root Elkies28.K28Z031.datum198.root
    78613 78614 78615
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum196 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum196 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum196 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum197 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum197 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum197 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum198 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum198 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum198 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78615, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146789) =
      [(78613, 2), (78614, 2), (78615, 2)])

/-- Fully split scalar CSR row 146790, above 1001933. -/
theorem row_146790 : ordinaryPi (FullData.A.row (146790 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001933) := ⟨Elkies28.K28Z031.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146790 : Fin 149155) 1001933
    Elkies28.K28Z031.datum201.translatedRoot Elkies28.K28Z031.datum202.translatedRoot Elkies28.K28Z031.datum203.translatedRoot
    Elkies28.K28Z031.datum201.exponent Elkies28.K28Z031.datum202.exponent Elkies28.K28Z031.datum203.exponent
    Elkies28.K28Z031.datum201.root Elkies28.K28Z031.datum202.root Elkies28.K28Z031.datum203.root
    78618 78619 78620
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum201 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum201 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum201 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum202 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum202 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum202 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum203 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum203 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum203 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78620, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146790) =
      [(78618, 2), (78619, 2), (78620, 2)])

/-- Fully split scalar CSR row 146791, above 1001983. -/
theorem row_146791 : ordinaryPi (FullData.A.row (146791 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1001983) := ⟨Elkies28.K28Z031.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146791 : Fin 149155) 1001983
    Elkies28.K28Z031.datum207.translatedRoot Elkies28.K28Z031.datum208.translatedRoot Elkies28.K28Z031.datum209.translatedRoot
    Elkies28.K28Z031.datum207.exponent Elkies28.K28Z031.datum208.exponent Elkies28.K28Z031.datum209.exponent
    Elkies28.K28Z031.datum207.root Elkies28.K28Z031.datum208.root Elkies28.K28Z031.datum209.root
    78624 78625 78626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum207 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum207 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum207 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum208 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum208 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum208 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum209 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum209 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum209 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146791) =
      [(78624, 2), (78625, 2), (78626, 2)])

/-- Fully split scalar CSR row 146792, above 1002263. -/
theorem row_146792 : ordinaryPi (FullData.A.row (146792 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1002263) := ⟨Elkies28.K28Z031.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146792 : Fin 149155) 1002263
    Elkies28.K28Z031.datum223.translatedRoot Elkies28.K28Z031.datum224.translatedRoot Elkies28.K28Z031.datum225.translatedRoot
    Elkies28.K28Z031.datum223.exponent Elkies28.K28Z031.datum224.exponent Elkies28.K28Z031.datum225.exponent
    Elkies28.K28Z031.datum223.root Elkies28.K28Z031.datum224.root Elkies28.K28Z031.datum225.root
    78640 78641 78642
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum223 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum223 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum223 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum224 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum224 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum224 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum225 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum225 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum225 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78642, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146792) =
      [(78640, 2), (78641, 2), (78642, 2)])

/-- Fully split scalar CSR row 146793, above 1002359. -/
theorem row_146793 : ordinaryPi (FullData.A.row (146793 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1002359) := ⟨Elkies28.K28Z031.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146793 : Fin 149155) 1002359
    Elkies28.K28Z031.datum229.translatedRoot Elkies28.K28Z031.datum230.translatedRoot Elkies28.K28Z031.datum231.translatedRoot
    Elkies28.K28Z031.datum229.exponent Elkies28.K28Z031.datum230.exponent Elkies28.K28Z031.datum231.exponent
    Elkies28.K28Z031.datum229.root Elkies28.K28Z031.datum230.root Elkies28.K28Z031.datum231.root
    78646 78647 78648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum229 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum229 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum229 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum230 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum230 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum230 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum231 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum231 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum231 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146793) =
      [(78646, 2), (78647, 2), (78648, 2)])

/-- Fully split scalar CSR row 146794, above 1002377. -/
theorem row_146794 : ordinaryPi (FullData.A.row (146794 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1002377) := ⟨Elkies28.K28Z031.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146794 : Fin 149155) 1002377
    Elkies28.K28Z031.datum233.translatedRoot Elkies28.K28Z031.datum234.translatedRoot Elkies28.K28Z031.datum235.translatedRoot
    Elkies28.K28Z031.datum233.exponent Elkies28.K28Z031.datum234.exponent Elkies28.K28Z031.datum235.exponent
    Elkies28.K28Z031.datum233.root Elkies28.K28Z031.datum234.root Elkies28.K28Z031.datum235.root
    78650 78651 78652
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum233 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum233 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum233 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum234 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum234 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum234 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum235 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum235 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum235 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78652, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146794) =
      [(78650, 2), (78651, 2), (78652, 2)])

/-- Fully split scalar CSR row 146795, above 1002583. -/
theorem row_146795 : ordinaryPi (FullData.A.row (146795 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1002583) := ⟨Elkies28.K28Z031.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146795 : Fin 149155) 1002583
    Elkies28.K28Z031.datum244.translatedRoot Elkies28.K28Z031.datum245.translatedRoot Elkies28.K28Z031.datum246.translatedRoot
    Elkies28.K28Z031.datum244.exponent Elkies28.K28Z031.datum245.exponent Elkies28.K28Z031.datum246.exponent
    Elkies28.K28Z031.datum244.root Elkies28.K28Z031.datum245.root Elkies28.K28Z031.datum246.root
    78661 78662 78663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum244 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum244 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum244 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum245 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum245 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum245 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum246 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum246 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum246 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146795) =
      [(78661, 2), (78662, 2), (78663, 2)])

/-- Fully split scalar CSR row 146796, above 1002787. -/
theorem row_146796 : ordinaryPi (FullData.A.row (146796 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1002787) := ⟨Elkies28.K28Z031.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146796 : Fin 149155) 1002787
    Elkies28.K28Z031.datum252.translatedRoot Elkies28.K28Z031.datum253.translatedRoot Elkies28.K28Z031.datum254.translatedRoot
    Elkies28.K28Z031.datum252.exponent Elkies28.K28Z031.datum253.exponent Elkies28.K28Z031.datum254.exponent
    Elkies28.K28Z031.datum252.root Elkies28.K28Z031.datum253.root Elkies28.K28Z031.datum254.root
    78669 78670 78671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum252 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum252 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum252 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum253 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum253 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum253 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum254 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum254 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum254 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146796) =
      [(78669, 2), (78670, 2), (78671, 2)])

/-- Fully split scalar CSR row 146797, above 1002863. -/
theorem row_146797 : ordinaryPi (FullData.A.row (146797 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1002863) := ⟨Elkies28.K28Z031.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146797 : Fin 149155) 1002863
    Elkies28.K28Z031.datum259.translatedRoot Elkies28.K28Z031.datum260.translatedRoot Elkies28.K28Z031.datum261.translatedRoot
    Elkies28.K28Z031.datum259.exponent Elkies28.K28Z031.datum260.exponent Elkies28.K28Z031.datum261.exponent
    Elkies28.K28Z031.datum259.root Elkies28.K28Z031.datum260.root Elkies28.K28Z031.datum261.root
    78676 78677 78678
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum259 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum259 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum259 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum260 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum260 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum260 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum261 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum261 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum261 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78678, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146797) =
      [(78676, 2), (78677, 2), (78678, 2)])

/-- Fully split scalar CSR row 146798, above 1002871. -/
theorem row_146798 : ordinaryPi (FullData.A.row (146798 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1002871) := ⟨Elkies28.K28Z031.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146798 : Fin 149155) 1002871
    Elkies28.K28Z031.datum262.translatedRoot Elkies28.K28Z031.datum263.translatedRoot Elkies28.K28Z031.datum264.translatedRoot
    Elkies28.K28Z031.datum262.exponent Elkies28.K28Z031.datum263.exponent Elkies28.K28Z031.datum264.exponent
    Elkies28.K28Z031.datum262.root Elkies28.K28Z031.datum263.root Elkies28.K28Z031.datum264.root
    78679 78680 78681
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum262 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum262 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum262 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum263 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum263 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum263 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum264 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum264 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum264 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78681, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146798) =
      [(78679, 2), (78680, 2), (78681, 2)])

/-- Fully split scalar CSR row 146799, above 1003201. -/
theorem row_146799 : ordinaryPi (FullData.A.row (146799 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1003201) := ⟨Elkies28.K28Z031.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146799 : Fin 149155) 1003201
    Elkies28.K28Z031.datum278.translatedRoot Elkies28.K28Z031.datum279.translatedRoot Elkies28.K28Z031.datum280.translatedRoot
    Elkies28.K28Z031.datum278.exponent Elkies28.K28Z031.datum279.exponent Elkies28.K28Z031.datum280.exponent
    Elkies28.K28Z031.datum278.root Elkies28.K28Z031.datum279.root Elkies28.K28Z031.datum280.root
    78695 78696 78697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum278 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum278 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum278 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum279 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum279 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum279 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum280 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum280 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum280 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146799) =
      [(78695, 2), (78696, 2), (78697, 2)])

/-- Fully split scalar CSR row 146800, above 1003259. -/
theorem row_146800 : ordinaryPi (FullData.A.row (146800 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1003259) := ⟨Elkies28.K28Z031.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146800 : Fin 149155) 1003259
    Elkies28.K28Z031.datum282.translatedRoot Elkies28.K28Z031.datum283.translatedRoot Elkies28.K28Z031.datum284.translatedRoot
    Elkies28.K28Z031.datum282.exponent Elkies28.K28Z031.datum283.exponent Elkies28.K28Z031.datum284.exponent
    Elkies28.K28Z031.datum282.root Elkies28.K28Z031.datum283.root Elkies28.K28Z031.datum284.root
    78699 78700 78701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum282 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum282 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum282 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum283 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum283 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum283 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum284 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum284 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum284 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146800) =
      [(78699, 2), (78700, 2), (78701, 2)])

/-- Fully split scalar CSR row 146801, above 1003273. -/
theorem row_146801 : ordinaryPi (FullData.A.row (146801 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1003273) := ⟨Elkies28.K28Z031.datum285.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146801 : Fin 149155) 1003273
    Elkies28.K28Z031.datum285.translatedRoot Elkies28.K28Z031.datum286.translatedRoot Elkies28.K28Z031.datum287.translatedRoot
    Elkies28.K28Z031.datum285.exponent Elkies28.K28Z031.datum286.exponent Elkies28.K28Z031.datum287.exponent
    Elkies28.K28Z031.datum285.root Elkies28.K28Z031.datum286.root Elkies28.K28Z031.datum287.root
    78702 78703 78704
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum285 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum285 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum285 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum286 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum286 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum286 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum287 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum287 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum287 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78704, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146801) =
      [(78702, 2), (78703, 2), (78704, 2)])

/-- Fully split scalar CSR row 146802, above 1003279. -/
theorem row_146802 : ordinaryPi (FullData.A.row (146802 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1003279) := ⟨Elkies28.K28Z031.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146802 : Fin 149155) 1003279
    Elkies28.K28Z031.datum288.translatedRoot Elkies28.K28Z031.datum289.translatedRoot Elkies28.K28Z031.datum290.translatedRoot
    Elkies28.K28Z031.datum288.exponent Elkies28.K28Z031.datum289.exponent Elkies28.K28Z031.datum290.exponent
    Elkies28.K28Z031.datum288.root Elkies28.K28Z031.datum289.root Elkies28.K28Z031.datum290.root
    78705 78706 78707
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum288 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum288 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum288 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum289 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum289 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum289 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum290 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum290 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum290 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78707, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146802) =
      [(78705, 2), (78706, 2), (78707, 2)])

/-- Fully split scalar CSR row 146803, above 1003367. -/
theorem row_146803 : ordinaryPi (FullData.A.row (146803 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1003367) := ⟨Elkies28.K28Z031.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146803 : Fin 149155) 1003367
    Elkies28.K28Z031.datum294.translatedRoot Elkies28.K28Z031.datum295.translatedRoot Elkies28.K28Z031.datum296.translatedRoot
    Elkies28.K28Z031.datum294.exponent Elkies28.K28Z031.datum295.exponent Elkies28.K28Z031.datum296.exponent
    Elkies28.K28Z031.datum294.root Elkies28.K28Z031.datum295.root Elkies28.K28Z031.datum296.root
    78711 78712 78713
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum294 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum294 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum294 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum295 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum295 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum295 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum296 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum296 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum296 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78713, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146803) =
      [(78711, 2), (78712, 2), (78713, 2)])

/-- Fully split scalar CSR row 146804, above 1003543. -/
theorem row_146804 : ordinaryPi (FullData.A.row (146804 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1003543) := ⟨Elkies28.K28Z031.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146804 : Fin 149155) 1003543
    Elkies28.K28Z031.datum304.translatedRoot Elkies28.K28Z031.datum305.translatedRoot Elkies28.K28Z031.datum306.translatedRoot
    Elkies28.K28Z031.datum304.exponent Elkies28.K28Z031.datum305.exponent Elkies28.K28Z031.datum306.exponent
    Elkies28.K28Z031.datum304.root Elkies28.K28Z031.datum305.root Elkies28.K28Z031.datum306.root
    78721 78722 78723
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum304 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum304 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum304 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum305 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum305 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum305 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum306 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum306 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum306 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78723, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146804) =
      [(78721, 2), (78722, 2), (78723, 2)])

/-- Fully split scalar CSR row 146805, above 1003627. -/
theorem row_146805 : ordinaryPi (FullData.A.row (146805 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1003627) := ⟨Elkies28.K28Z031.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146805 : Fin 149155) 1003627
    Elkies28.K28Z031.datum309.translatedRoot Elkies28.K28Z031.datum310.translatedRoot Elkies28.K28Z031.datum311.translatedRoot
    Elkies28.K28Z031.datum309.exponent Elkies28.K28Z031.datum310.exponent Elkies28.K28Z031.datum311.exponent
    Elkies28.K28Z031.datum309.root Elkies28.K28Z031.datum310.root Elkies28.K28Z031.datum311.root
    78726 78727 78728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum309 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum309 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum309 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum310 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum310 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum310 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum311 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum311 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum311 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146805) =
      [(78726, 2), (78727, 2), (78728, 2)])

/-- Fully split scalar CSR row 146806, above 1003631. -/
theorem row_146806 : ordinaryPi (FullData.A.row (146806 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1003631) := ⟨Elkies28.K28Z031.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146806 : Fin 149155) 1003631
    Elkies28.K28Z031.datum312.translatedRoot Elkies28.K28Z031.datum313.translatedRoot Elkies28.K28Z031.datum314.translatedRoot
    Elkies28.K28Z031.datum312.exponent Elkies28.K28Z031.datum313.exponent Elkies28.K28Z031.datum314.exponent
    Elkies28.K28Z031.datum312.root Elkies28.K28Z031.datum313.root Elkies28.K28Z031.datum314.root
    78729 78730 78731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum312 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum312 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum312 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum313 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum313 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum313 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum314 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum314 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum314 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146806) =
      [(78729, 2), (78730, 2), (78731, 2)])

/-- Fully split scalar CSR row 146807, above 1003729. -/
theorem row_146807 : ordinaryPi (FullData.A.row (146807 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1003729) := ⟨Elkies28.K28Z031.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146807 : Fin 149155) 1003729
    Elkies28.K28Z031.datum318.translatedRoot Elkies28.K28Z031.datum319.translatedRoot Elkies28.K28Z031.datum320.translatedRoot
    Elkies28.K28Z031.datum318.exponent Elkies28.K28Z031.datum319.exponent Elkies28.K28Z031.datum320.exponent
    Elkies28.K28Z031.datum318.root Elkies28.K28Z031.datum319.root Elkies28.K28Z031.datum320.root
    78735 78736 78737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum318 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum318 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum318 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum319 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum319 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum319 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum320 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum320 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum320 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146807) =
      [(78735, 2), (78736, 2), (78737, 2)])

/-- Fully split scalar CSR row 146808, above 1003757. -/
theorem row_146808 : ordinaryPi (FullData.A.row (146808 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1003757) := ⟨Elkies28.K28Z031.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146808 : Fin 149155) 1003757
    Elkies28.K28Z031.datum324.translatedRoot Elkies28.K28Z031.datum325.translatedRoot Elkies28.K28Z031.datum326.translatedRoot
    Elkies28.K28Z031.datum324.exponent Elkies28.K28Z031.datum325.exponent Elkies28.K28Z031.datum326.exponent
    Elkies28.K28Z031.datum324.root Elkies28.K28Z031.datum325.root Elkies28.K28Z031.datum326.root
    78741 78742 78743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum324 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum324 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum324 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum325 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum325 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum325 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum326 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum326 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum326 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146808) =
      [(78741, 2), (78742, 2), (78743, 2)])

/-- Fully split scalar CSR row 146809, above 1003879. -/
theorem row_146809 : ordinaryPi (FullData.A.row (146809 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1003879) := ⟨Elkies28.K28Z031.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146809 : Fin 149155) 1003879
    Elkies28.K28Z031.datum330.translatedRoot Elkies28.K28Z031.datum331.translatedRoot Elkies28.K28Z031.datum332.translatedRoot
    Elkies28.K28Z031.datum330.exponent Elkies28.K28Z031.datum331.exponent Elkies28.K28Z031.datum332.exponent
    Elkies28.K28Z031.datum330.root Elkies28.K28Z031.datum331.root Elkies28.K28Z031.datum332.root
    78747 78748 78749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum330 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum330 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum330 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum331 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum331 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum331 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum332 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum332 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum332 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146809) =
      [(78747, 2), (78748, 2), (78749, 2)])

/-- Fully split scalar CSR row 146810, above 1003963. -/
theorem row_146810 : ordinaryPi (FullData.A.row (146810 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1003963) := ⟨Elkies28.K28Z031.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146810 : Fin 149155) 1003963
    Elkies28.K28Z031.datum338.translatedRoot Elkies28.K28Z031.datum339.translatedRoot Elkies28.K28Z031.datum340.translatedRoot
    Elkies28.K28Z031.datum338.exponent Elkies28.K28Z031.datum339.exponent Elkies28.K28Z031.datum340.exponent
    Elkies28.K28Z031.datum338.root Elkies28.K28Z031.datum339.root Elkies28.K28Z031.datum340.root
    78755 78756 78757
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum338 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum338 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum338 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum339 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum339 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum339 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum340 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum340 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum340 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78757, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146810) =
      [(78755, 2), (78756, 2), (78757, 2)])

/-- Fully split scalar CSR row 146811, above 1004027. -/
theorem row_146811 : ordinaryPi (FullData.A.row (146811 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1004027) := ⟨Elkies28.K28Z031.datum341.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146811 : Fin 149155) 1004027
    Elkies28.K28Z031.datum341.translatedRoot Elkies28.K28Z031.datum342.translatedRoot Elkies28.K28Z031.datum343.translatedRoot
    Elkies28.K28Z031.datum341.exponent Elkies28.K28Z031.datum342.exponent Elkies28.K28Z031.datum343.exponent
    Elkies28.K28Z031.datum341.root Elkies28.K28Z031.datum342.root Elkies28.K28Z031.datum343.root
    78758 78759 78760
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum341 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum341 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum341 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum342 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum342 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum342 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum343 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum343 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum343 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78760, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146811) =
      [(78758, 2), (78759, 2), (78760, 2)])

/-- Fully split scalar CSR row 146812, above 1004287. -/
theorem row_146812 : ordinaryPi (FullData.A.row (146812 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1004287) := ⟨Elkies28.K28Z031.datum351.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146812 : Fin 149155) 1004287
    Elkies28.K28Z031.datum351.translatedRoot Elkies28.K28Z031.datum352.translatedRoot Elkies28.K28Z031.datum353.translatedRoot
    Elkies28.K28Z031.datum351.exponent Elkies28.K28Z031.datum352.exponent Elkies28.K28Z031.datum353.exponent
    Elkies28.K28Z031.datum351.root Elkies28.K28Z031.datum352.root Elkies28.K28Z031.datum353.root
    78768 78769 78770
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum351 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum351 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum351 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum352 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum352 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum352 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum353 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum353 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum353 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78770, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146812) =
      [(78768, 2), (78769, 2), (78770, 2)])

/-- Fully split scalar CSR row 146813, above 1004323. -/
theorem row_146813 : ordinaryPi (FullData.A.row (146813 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1004323) := ⟨Elkies28.K28Z031.datum357.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146813 : Fin 149155) 1004323
    Elkies28.K28Z031.datum357.translatedRoot Elkies28.K28Z031.datum358.translatedRoot Elkies28.K28Z031.datum359.translatedRoot
    Elkies28.K28Z031.datum357.exponent Elkies28.K28Z031.datum358.exponent Elkies28.K28Z031.datum359.exponent
    Elkies28.K28Z031.datum357.root Elkies28.K28Z031.datum358.root Elkies28.K28Z031.datum359.root
    78774 78775 78776
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum357 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum357 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum357 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum358 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum358 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum358 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum359 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum359 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum359 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78776, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146813) =
      [(78774, 2), (78775, 2), (78776, 2)])

/-- Fully split scalar CSR row 146814, above 1004363. -/
theorem row_146814 : ordinaryPi (FullData.A.row (146814 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1004363) := ⟨Elkies28.K28Z031.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146814 : Fin 149155) 1004363
    Elkies28.K28Z031.datum360.translatedRoot Elkies28.K28Z031.datum361.translatedRoot Elkies28.K28Z031.datum362.translatedRoot
    Elkies28.K28Z031.datum360.exponent Elkies28.K28Z031.datum361.exponent Elkies28.K28Z031.datum362.exponent
    Elkies28.K28Z031.datum360.root Elkies28.K28Z031.datum361.root Elkies28.K28Z031.datum362.root
    78777 78778 78779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum360 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum360 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum360 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum361 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum361 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum361 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum362 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum362 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum362 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146814) =
      [(78777, 2), (78778, 2), (78779, 2)])

/-- Fully split scalar CSR row 146815, above 1004371. -/
theorem row_146815 : ordinaryPi (FullData.A.row (146815 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1004371) := ⟨Elkies28.K28Z031.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146815 : Fin 149155) 1004371
    Elkies28.K28Z031.datum363.translatedRoot Elkies28.K28Z031.datum364.translatedRoot Elkies28.K28Z031.datum365.translatedRoot
    Elkies28.K28Z031.datum363.exponent Elkies28.K28Z031.datum364.exponent Elkies28.K28Z031.datum365.exponent
    Elkies28.K28Z031.datum363.root Elkies28.K28Z031.datum364.root Elkies28.K28Z031.datum365.root
    78780 78781 78782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum363 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum363 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum363 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum364 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum364 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum364 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum365 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum365 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum365 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146815) =
      [(78780, 2), (78781, 2), (78782, 2)])

/-- Fully split scalar CSR row 146816, above 1004401. -/
theorem row_146816 : ordinaryPi (FullData.A.row (146816 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1004401) := ⟨Elkies28.K28Z031.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146816 : Fin 149155) 1004401
    Elkies28.K28Z031.datum366.translatedRoot Elkies28.K28Z031.datum367.translatedRoot Elkies28.K28Z031.datum368.translatedRoot
    Elkies28.K28Z031.datum366.exponent Elkies28.K28Z031.datum367.exponent Elkies28.K28Z031.datum368.exponent
    Elkies28.K28Z031.datum366.root Elkies28.K28Z031.datum367.root Elkies28.K28Z031.datum368.root
    78783 78784 78785
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum366 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum366 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum366 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum367 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum367 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum367 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum368 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum368 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum368 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78785, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146816) =
      [(78783, 2), (78784, 2), (78785, 2)])

/-- Fully split scalar CSR row 146817, above 1004651. -/
theorem row_146817 : ordinaryPi (FullData.A.row (146817 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1004651) := ⟨Elkies28.K28Z031.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146817 : Fin 149155) 1004651
    Elkies28.K28Z031.datum374.translatedRoot Elkies28.K28Z031.datum375.translatedRoot Elkies28.K28Z031.datum376.translatedRoot
    Elkies28.K28Z031.datum374.exponent Elkies28.K28Z031.datum375.exponent Elkies28.K28Z031.datum376.exponent
    Elkies28.K28Z031.datum374.root Elkies28.K28Z031.datum375.root Elkies28.K28Z031.datum376.root
    78791 78792 78793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum374 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum374 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum374 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum375 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum375 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum375 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum376 ∈ Elkies28.K28C393.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum376 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum376 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146817) =
      [(78791, 2), (78792, 2), (78793, 2)])

/-- Fully split scalar CSR row 146818, above 1004761. -/
theorem row_146818 : ordinaryPi (FullData.A.row (146818 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1004761) := ⟨Elkies28.K28Z031.datum385.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146818 : Fin 149155) 1004761
    Elkies28.K28Z031.datum385.translatedRoot Elkies28.K28Z031.datum386.translatedRoot Elkies28.K28Z031.datum387.translatedRoot
    Elkies28.K28Z031.datum385.exponent Elkies28.K28Z031.datum386.exponent Elkies28.K28Z031.datum387.exponent
    Elkies28.K28Z031.datum385.root Elkies28.K28Z031.datum386.root Elkies28.K28Z031.datum387.root
    78802 78803 78804
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum385 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum385 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum385 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum386 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum386 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum386 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum387 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum387 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum387 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78804, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146818) =
      [(78802, 2), (78803, 2), (78804, 2)])

/-- Fully split scalar CSR row 146819, above 1004903. -/
theorem row_146819 : ordinaryPi (FullData.A.row (146819 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1004903) := ⟨Elkies28.K28Z031.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146819 : Fin 149155) 1004903
    Elkies28.K28Z031.datum389.translatedRoot Elkies28.K28Z031.datum390.translatedRoot Elkies28.K28Z031.datum391.translatedRoot
    Elkies28.K28Z031.datum389.exponent Elkies28.K28Z031.datum390.exponent Elkies28.K28Z031.datum391.exponent
    Elkies28.K28Z031.datum389.root Elkies28.K28Z031.datum390.root Elkies28.K28Z031.datum391.root
    78806 78807 78808
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum389 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum389 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum389 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum390 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum390 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum390 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum391 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum391 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum391 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78808, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146819) =
      [(78806, 2), (78807, 2), (78808, 2)])

/-- Fully split scalar CSR row 146820, above 1005019. -/
theorem row_146820 : ordinaryPi (FullData.A.row (146820 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1005019) := ⟨Elkies28.K28Z031.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146820 : Fin 149155) 1005019
    Elkies28.K28Z031.datum397.translatedRoot Elkies28.K28Z031.datum398.translatedRoot Elkies28.K28Z031.datum399.translatedRoot
    Elkies28.K28Z031.datum397.exponent Elkies28.K28Z031.datum398.exponent Elkies28.K28Z031.datum399.exponent
    Elkies28.K28Z031.datum397.root Elkies28.K28Z031.datum398.root Elkies28.K28Z031.datum399.root
    78814 78815 78816
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum397 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum397 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum397 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum398 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum398 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum398 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum399 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum399 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum399 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78816, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146820) =
      [(78814, 2), (78815, 2), (78816, 2)])

/-- Fully split scalar CSR row 146821, above 1005049. -/
theorem row_146821 : ordinaryPi (FullData.A.row (146821 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1005049) := ⟨Elkies28.K28Z031.datum401.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146821 : Fin 149155) 1005049
    Elkies28.K28Z031.datum401.translatedRoot Elkies28.K28Z031.datum402.translatedRoot Elkies28.K28Z031.datum403.translatedRoot
    Elkies28.K28Z031.datum401.exponent Elkies28.K28Z031.datum402.exponent Elkies28.K28Z031.datum403.exponent
    Elkies28.K28Z031.datum401.root Elkies28.K28Z031.datum402.root Elkies28.K28Z031.datum403.root
    78818 78819 78820
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum401 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum401 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum401 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum402 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum402 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum402 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum403 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum403 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum403 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78820, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146821) =
      [(78818, 2), (78819, 2), (78820, 2)])

/-- Fully split scalar CSR row 146822, above 1005071. -/
theorem row_146822 : ordinaryPi (FullData.A.row (146822 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1005071) := ⟨Elkies28.K28Z031.datum404.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146822 : Fin 149155) 1005071
    Elkies28.K28Z031.datum404.translatedRoot Elkies28.K28Z031.datum405.translatedRoot Elkies28.K28Z031.datum406.translatedRoot
    Elkies28.K28Z031.datum404.exponent Elkies28.K28Z031.datum405.exponent Elkies28.K28Z031.datum406.exponent
    Elkies28.K28Z031.datum404.root Elkies28.K28Z031.datum405.root Elkies28.K28Z031.datum406.root
    78821 78822 78823
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum404 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum404 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum404 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum405 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum405 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum405 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum406 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum406 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum406 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78823, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146822) =
      [(78821, 2), (78822, 2), (78823, 2)])

/-- Fully split scalar CSR row 146823, above 1005239. -/
theorem row_146823 : ordinaryPi (FullData.A.row (146823 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1005239) := ⟨Elkies28.K28Z031.datum416.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146823 : Fin 149155) 1005239
    Elkies28.K28Z031.datum416.translatedRoot Elkies28.K28Z031.datum417.translatedRoot Elkies28.K28Z031.datum418.translatedRoot
    Elkies28.K28Z031.datum416.exponent Elkies28.K28Z031.datum417.exponent Elkies28.K28Z031.datum418.exponent
    Elkies28.K28Z031.datum416.root Elkies28.K28Z031.datum417.root Elkies28.K28Z031.datum418.root
    78833 78834 78835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum416 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum416 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum416 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum417 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum417 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum417 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum418 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum418 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum418 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146823) =
      [(78833, 2), (78834, 2), (78835, 2)])

/-- Fully split scalar CSR row 146824, above 1005481. -/
theorem row_146824 : ordinaryPi (FullData.A.row (146824 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1005481) := ⟨Elkies28.K28Z031.datum428.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146824 : Fin 149155) 1005481
    Elkies28.K28Z031.datum428.translatedRoot Elkies28.K28Z031.datum429.translatedRoot Elkies28.K28Z031.datum430.translatedRoot
    Elkies28.K28Z031.datum428.exponent Elkies28.K28Z031.datum429.exponent Elkies28.K28Z031.datum430.exponent
    Elkies28.K28Z031.datum428.root Elkies28.K28Z031.datum429.root Elkies28.K28Z031.datum430.root
    78845 78846 78847
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum428 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum428 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum428 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum429 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum429 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum429 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum430 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum430 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum430 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78847, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146824) =
      [(78845, 2), (78846, 2), (78847, 2)])

/-- Fully split scalar CSR row 146825, above 1005527. -/
theorem row_146825 : ordinaryPi (FullData.A.row (146825 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1005527) := ⟨Elkies28.K28Z031.datum431.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146825 : Fin 149155) 1005527
    Elkies28.K28Z031.datum431.translatedRoot Elkies28.K28Z031.datum432.translatedRoot Elkies28.K28Z031.datum433.translatedRoot
    Elkies28.K28Z031.datum431.exponent Elkies28.K28Z031.datum432.exponent Elkies28.K28Z031.datum433.exponent
    Elkies28.K28Z031.datum431.root Elkies28.K28Z031.datum432.root Elkies28.K28Z031.datum433.root
    78848 78849 78850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum431 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum431 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum431 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum432 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum432 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum432 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum433 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum433 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum433 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146825) =
      [(78848, 2), (78849, 2), (78850, 2)])

/-- Fully split scalar CSR row 146826, above 1005619. -/
theorem row_146826 : ordinaryPi (FullData.A.row (146826 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1005619) := ⟨Elkies28.K28Z031.datum437.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146826 : Fin 149155) 1005619
    Elkies28.K28Z031.datum437.translatedRoot Elkies28.K28Z031.datum438.translatedRoot Elkies28.K28Z031.datum439.translatedRoot
    Elkies28.K28Z031.datum437.exponent Elkies28.K28Z031.datum438.exponent Elkies28.K28Z031.datum439.exponent
    Elkies28.K28Z031.datum437.root Elkies28.K28Z031.datum438.root Elkies28.K28Z031.datum439.root
    78854 78855 78856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum437 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum437 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum437 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum438 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum438 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum438 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum439 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum439 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum439 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146826) =
      [(78854, 2), (78855, 2), (78856, 2)])

/-- Fully split scalar CSR row 146827, above 1005637. -/
theorem row_146827 : ordinaryPi (FullData.A.row (146827 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1005637) := ⟨Elkies28.K28Z031.datum440.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146827 : Fin 149155) 1005637
    Elkies28.K28Z031.datum440.translatedRoot Elkies28.K28Z031.datum441.translatedRoot Elkies28.K28Z031.datum442.translatedRoot
    Elkies28.K28Z031.datum440.exponent Elkies28.K28Z031.datum441.exponent Elkies28.K28Z031.datum442.exponent
    Elkies28.K28Z031.datum440.root Elkies28.K28Z031.datum441.root Elkies28.K28Z031.datum442.root
    78857 78858 78859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum440 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum440 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum440 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum441 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum441 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum441 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum442 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum442 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum442 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146827) =
      [(78857, 2), (78858, 2), (78859, 2)])

/-- Fully split scalar CSR row 146828, above 1005647. -/
theorem row_146828 : ordinaryPi (FullData.A.row (146828 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1005647) := ⟨Elkies28.K28Z031.datum444.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146828 : Fin 149155) 1005647
    Elkies28.K28Z031.datum444.translatedRoot Elkies28.K28Z031.datum445.translatedRoot Elkies28.K28Z031.datum446.translatedRoot
    Elkies28.K28Z031.datum444.exponent Elkies28.K28Z031.datum445.exponent Elkies28.K28Z031.datum446.exponent
    Elkies28.K28Z031.datum444.root Elkies28.K28Z031.datum445.root Elkies28.K28Z031.datum446.root
    78861 78862 78863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum444 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum444 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum444 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum445 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum445 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum445 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum446 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum446 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum446 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146828) =
      [(78861, 2), (78862, 2), (78863, 2)])

/-- Fully split scalar CSR row 146829, above 1005661. -/
theorem row_146829 : ordinaryPi (FullData.A.row (146829 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1005661) := ⟨Elkies28.K28Z031.datum447.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146829 : Fin 149155) 1005661
    Elkies28.K28Z031.datum447.translatedRoot Elkies28.K28Z031.datum448.translatedRoot Elkies28.K28Z031.datum449.translatedRoot
    Elkies28.K28Z031.datum447.exponent Elkies28.K28Z031.datum448.exponent Elkies28.K28Z031.datum449.exponent
    Elkies28.K28Z031.datum447.root Elkies28.K28Z031.datum448.root Elkies28.K28Z031.datum449.root
    78864 78865 78866
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum447 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum447 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum447 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum448 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum448 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum448 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum449 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum449 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum449 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78866, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146829) =
      [(78864, 2), (78865, 2), (78866, 2)])

/-- Fully split scalar CSR row 146830, above 1005761. -/
theorem row_146830 : ordinaryPi (FullData.A.row (146830 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1005761) := ⟨Elkies28.K28Z031.datum454.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146830 : Fin 149155) 1005761
    Elkies28.K28Z031.datum454.translatedRoot Elkies28.K28Z031.datum455.translatedRoot Elkies28.K28Z031.datum456.translatedRoot
    Elkies28.K28Z031.datum454.exponent Elkies28.K28Z031.datum455.exponent Elkies28.K28Z031.datum456.exponent
    Elkies28.K28Z031.datum454.root Elkies28.K28Z031.datum455.root Elkies28.K28Z031.datum456.root
    78871 78872 78873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum454 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum454 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum454 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum455 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum455 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum455 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum456 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum456 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum456 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146830) =
      [(78871, 2), (78872, 2), (78873, 2)])

/-- Fully split scalar CSR row 146831, above 1006219. -/
theorem row_146831 : ordinaryPi (FullData.A.row (146831 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1006219) := ⟨Elkies28.K28Z031.datum476.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146831 : Fin 149155) 1006219
    Elkies28.K28Z031.datum476.translatedRoot Elkies28.K28Z031.datum477.translatedRoot Elkies28.K28Z031.datum478.translatedRoot
    Elkies28.K28Z031.datum476.exponent Elkies28.K28Z031.datum477.exponent Elkies28.K28Z031.datum478.exponent
    Elkies28.K28Z031.datum476.root Elkies28.K28Z031.datum477.root Elkies28.K28Z031.datum478.root
    78893 78894 78895
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum476 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum476 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum476 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum477 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum477 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum477 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum478 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum478 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum478 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78895, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146831) =
      [(78893, 2), (78894, 2), (78895, 2)])

/-- Fully split scalar CSR row 146832, above 1006253. -/
theorem row_146832 : ordinaryPi (FullData.A.row (146832 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1006253) := ⟨Elkies28.K28Z031.datum482.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146832 : Fin 149155) 1006253
    Elkies28.K28Z031.datum482.translatedRoot Elkies28.K28Z031.datum483.translatedRoot Elkies28.K28Z031.datum484.translatedRoot
    Elkies28.K28Z031.datum482.exponent Elkies28.K28Z031.datum483.exponent Elkies28.K28Z031.datum484.exponent
    Elkies28.K28Z031.datum482.root Elkies28.K28Z031.datum483.root Elkies28.K28Z031.datum484.root
    78899 78900 78901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum482 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum482 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum482 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum483 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum483 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum483 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum484 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum484 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum484 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146832) =
      [(78899, 2), (78900, 2), (78901, 2)])

/-- Fully split scalar CSR row 146833, above 1006279. -/
theorem row_146833 : ordinaryPi (FullData.A.row (146833 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1006279) := ⟨Elkies28.K28Z031.datum485.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146833 : Fin 149155) 1006279
    Elkies28.K28Z031.datum485.translatedRoot Elkies28.K28Z031.datum486.translatedRoot Elkies28.K28Z031.datum487.translatedRoot
    Elkies28.K28Z031.datum485.exponent Elkies28.K28Z031.datum486.exponent Elkies28.K28Z031.datum487.exponent
    Elkies28.K28Z031.datum485.root Elkies28.K28Z031.datum486.root Elkies28.K28Z031.datum487.root
    78902 78903 78904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum485 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum485 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum485 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum486 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum486 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum486 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum487 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum487 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum487 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146833) =
      [(78902, 2), (78903, 2), (78904, 2)])

/-- Fully split scalar CSR row 146834, above 1006309. -/
theorem row_146834 : ordinaryPi (FullData.A.row (146834 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1006309) := ⟨Elkies28.K28Z031.datum490.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146834 : Fin 149155) 1006309
    Elkies28.K28Z031.datum490.translatedRoot Elkies28.K28Z031.datum491.translatedRoot Elkies28.K28Z031.datum492.translatedRoot
    Elkies28.K28Z031.datum490.exponent Elkies28.K28Z031.datum491.exponent Elkies28.K28Z031.datum492.exponent
    Elkies28.K28Z031.datum490.root Elkies28.K28Z031.datum491.root Elkies28.K28Z031.datum492.root
    78907 78908 78909
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum490 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum490 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum490 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum491 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum491 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum491 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum492 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum492 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum492 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78909, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146834) =
      [(78907, 2), (78908, 2), (78909, 2)])

/-- Fully split scalar CSR row 146835, above 1006351. -/
theorem row_146835 : ordinaryPi (FullData.A.row (146835 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1006351) := ⟨Elkies28.K28Z031.datum496.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146835 : Fin 149155) 1006351
    Elkies28.K28Z031.datum496.translatedRoot Elkies28.K28Z031.datum497.translatedRoot Elkies28.K28Z031.datum498.translatedRoot
    Elkies28.K28Z031.datum496.exponent Elkies28.K28Z031.datum497.exponent Elkies28.K28Z031.datum498.exponent
    Elkies28.K28Z031.datum496.root Elkies28.K28Z031.datum497.root Elkies28.K28Z031.datum498.root
    78913 78914 78915
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum496 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum496 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum496 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum497 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum497 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum497 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum498 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum498 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum498 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78915, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146835) =
      [(78913, 2), (78914, 2), (78915, 2)])

/-- Fully split scalar CSR row 146836, above 1006463. -/
theorem row_146836 : ordinaryPi (FullData.A.row (146836 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1006463) := ⟨Elkies28.K28Z031.datum501.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146836 : Fin 149155) 1006463
    Elkies28.K28Z031.datum501.translatedRoot Elkies28.K28Z031.datum502.translatedRoot Elkies28.K28Z031.datum503.translatedRoot
    Elkies28.K28Z031.datum501.exponent Elkies28.K28Z031.datum502.exponent Elkies28.K28Z031.datum503.exponent
    Elkies28.K28Z031.datum501.root Elkies28.K28Z031.datum502.root Elkies28.K28Z031.datum503.root
    78918 78919 78920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum501 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum501 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum501 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum502 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum502 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum502 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum503 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum503 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum503 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146836) =
      [(78918, 2), (78919, 2), (78920, 2)])

/-- Fully split scalar CSR row 146837, above 1006507. -/
theorem row_146837 : ordinaryPi (FullData.A.row (146837 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1006507) := ⟨Elkies28.K28Z031.datum506.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146837 : Fin 149155) 1006507
    Elkies28.K28Z031.datum506.translatedRoot Elkies28.K28Z031.datum507.translatedRoot Elkies28.K28Z031.datum508.translatedRoot
    Elkies28.K28Z031.datum506.exponent Elkies28.K28Z031.datum507.exponent Elkies28.K28Z031.datum508.exponent
    Elkies28.K28Z031.datum506.root Elkies28.K28Z031.datum507.root Elkies28.K28Z031.datum508.root
    78923 78924 78925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum506 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum506 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum506 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum507 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum507 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum507 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum508 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum508 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum508 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146837) =
      [(78923, 2), (78924, 2), (78925, 2)])

/-- Fully split scalar CSR row 146838, above 1006531. -/
theorem row_146838 : ordinaryPi (FullData.A.row (146838 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1006531) := ⟨Elkies28.K28Z031.datum510.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146838 : Fin 149155) 1006531
    Elkies28.K28Z031.datum510.translatedRoot Elkies28.K28Z031.datum511.translatedRoot Elkies28.K28Z031.datum512.translatedRoot
    Elkies28.K28Z031.datum510.exponent Elkies28.K28Z031.datum511.exponent Elkies28.K28Z031.datum512.exponent
    Elkies28.K28Z031.datum510.root Elkies28.K28Z031.datum511.root Elkies28.K28Z031.datum512.root
    78927 78928 78929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum510 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum510 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum510 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum511 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum511 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum511 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum512 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum512 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum512 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146838) =
      [(78927, 2), (78928, 2), (78929, 2)])

/-- Fully split scalar CSR row 146839, above 1006543. -/
theorem row_146839 : ordinaryPi (FullData.A.row (146839 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1006543) := ⟨Elkies28.K28Z031.datum513.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146839 : Fin 149155) 1006543
    Elkies28.K28Z031.datum513.translatedRoot Elkies28.K28Z031.datum514.translatedRoot Elkies28.K28Z031.datum515.translatedRoot
    Elkies28.K28Z031.datum513.exponent Elkies28.K28Z031.datum514.exponent Elkies28.K28Z031.datum515.exponent
    Elkies28.K28Z031.datum513.root Elkies28.K28Z031.datum514.root Elkies28.K28Z031.datum515.root
    78930 78931 78932
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum513 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum513 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum513 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum514 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum514 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum514 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum515 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum515 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum515 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78932, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146839) =
      [(78930, 2), (78931, 2), (78932, 2)])

/-- Fully split scalar CSR row 146840, above 1006609. -/
theorem row_146840 : ordinaryPi (FullData.A.row (146840 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1006609) := ⟨Elkies28.K28Z031.datum519.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146840 : Fin 149155) 1006609
    Elkies28.K28Z031.datum519.translatedRoot Elkies28.K28Z031.datum520.translatedRoot Elkies28.K28Z031.datum521.translatedRoot
    Elkies28.K28Z031.datum519.exponent Elkies28.K28Z031.datum520.exponent Elkies28.K28Z031.datum521.exponent
    Elkies28.K28Z031.datum519.root Elkies28.K28Z031.datum520.root Elkies28.K28Z031.datum521.root
    78936 78937 78938
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum519 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum519 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum519 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum520 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum520 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum520 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum521 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum521 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum521 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78938, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146840) =
      [(78936, 2), (78937, 2), (78938, 2)])

/-- Fully split scalar CSR row 146841, above 1006751. -/
theorem row_146841 : ordinaryPi (FullData.A.row (146841 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1006751) := ⟨Elkies28.K28Z031.datum527.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146841 : Fin 149155) 1006751
    Elkies28.K28Z031.datum527.translatedRoot Elkies28.K28Z031.datum528.translatedRoot Elkies28.K28Z031.datum529.translatedRoot
    Elkies28.K28Z031.datum527.exponent Elkies28.K28Z031.datum528.exponent Elkies28.K28Z031.datum529.exponent
    Elkies28.K28Z031.datum527.root Elkies28.K28Z031.datum528.root Elkies28.K28Z031.datum529.root
    78944 78945 78946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum527 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum527 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum527 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum528 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum528 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum528 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum529 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum529 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum529 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146841) =
      [(78944, 2), (78945, 2), (78946, 2)])

/-- Fully split scalar CSR row 146842, above 1006883. -/
theorem row_146842 : ordinaryPi (FullData.A.row (146842 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1006883) := ⟨Elkies28.K28Z031.datum537.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146842 : Fin 149155) 1006883
    Elkies28.K28Z031.datum537.translatedRoot Elkies28.K28Z031.datum538.translatedRoot Elkies28.K28Z031.datum539.translatedRoot
    Elkies28.K28Z031.datum537.exponent Elkies28.K28Z031.datum538.exponent Elkies28.K28Z031.datum539.exponent
    Elkies28.K28Z031.datum537.root Elkies28.K28Z031.datum538.root Elkies28.K28Z031.datum539.root
    78954 78955 78956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum537 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum537 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum537 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum538 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum538 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum538 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum539 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum539 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum539 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146842) =
      [(78954, 2), (78955, 2), (78956, 2)])

/-- Fully split scalar CSR row 146843, above 1006949. -/
theorem row_146843 : ordinaryPi (FullData.A.row (146843 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1006949) := ⟨Elkies28.K28Z031.datum543.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146843 : Fin 149155) 1006949
    Elkies28.K28Z031.datum543.translatedRoot Elkies28.K28Z031.datum544.translatedRoot Elkies28.K28Z031.datum545.translatedRoot
    Elkies28.K28Z031.datum543.exponent Elkies28.K28Z031.datum544.exponent Elkies28.K28Z031.datum545.exponent
    Elkies28.K28Z031.datum543.root Elkies28.K28Z031.datum544.root Elkies28.K28Z031.datum545.root
    78960 78961 78962
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum543 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum543 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum543 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum544 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum544 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum544 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum545 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum545 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum545 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78962, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146843) =
      [(78960, 2), (78961, 2), (78962, 2)])

/-- Fully split scalar CSR row 146844, above 1006979. -/
theorem row_146844 : ordinaryPi (FullData.A.row (146844 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1006979) := ⟨Elkies28.K28Z031.datum546.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146844 : Fin 149155) 1006979
    Elkies28.K28Z031.datum546.translatedRoot Elkies28.K28Z031.datum547.translatedRoot Elkies28.K28Z031.datum548.translatedRoot
    Elkies28.K28Z031.datum546.exponent Elkies28.K28Z031.datum547.exponent Elkies28.K28Z031.datum548.exponent
    Elkies28.K28Z031.datum546.root Elkies28.K28Z031.datum547.root Elkies28.K28Z031.datum548.root
    78963 78964 78965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum546 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum546 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum546 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum547 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum547 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum547 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum548 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum548 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum548 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146844) =
      [(78963, 2), (78964, 2), (78965, 2)])

/-- Fully split scalar CSR row 146845, above 1007119. -/
theorem row_146845 : ordinaryPi (FullData.A.row (146845 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1007119) := ⟨Elkies28.K28Z031.datum556.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146845 : Fin 149155) 1007119
    Elkies28.K28Z031.datum556.translatedRoot Elkies28.K28Z031.datum557.translatedRoot Elkies28.K28Z031.datum558.translatedRoot
    Elkies28.K28Z031.datum556.exponent Elkies28.K28Z031.datum557.exponent Elkies28.K28Z031.datum558.exponent
    Elkies28.K28Z031.datum556.root Elkies28.K28Z031.datum557.root Elkies28.K28Z031.datum558.root
    78973 78974 78975
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum556 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum556 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum556 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum557 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum557 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum557 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum558 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum558 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum558 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78975, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146845) =
      [(78973, 2), (78974, 2), (78975, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
