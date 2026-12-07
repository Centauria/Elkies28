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
/-- Fully split scalar CSR row 141646, above 583673. -/
theorem row_141646 : ordinaryPi (FullData.A.row (141646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 583673) := ⟨Elkies28.K28Z000.datum418.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141646 : Fin 149155) 583673
    Elkies28.K28Z000.datum418.translatedRoot Elkies28.K28Z000.datum419.translatedRoot Elkies28.K28Z000.datum420.translatedRoot
    Elkies28.K28Z000.datum418.exponent Elkies28.K28Z000.datum419.exponent Elkies28.K28Z000.datum420.exponent
    Elkies28.K28Z000.datum418.root Elkies28.K28Z000.datum419.root Elkies28.K28Z000.datum420.root
    47835 47836 47837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum418 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum418 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum418 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum419 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum419 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum419 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum420 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum420 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum420 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141646) =
      [(47835, 2), (47836, 2), (47837, 2)])

/-- Fully split scalar CSR row 141647, above 583733. -/
theorem row_141647 : ordinaryPi (FullData.A.row (141647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 583733) := ⟨Elkies28.K28Z000.datum423.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141647 : Fin 149155) 583733
    Elkies28.K28Z000.datum423.translatedRoot Elkies28.K28Z000.datum424.translatedRoot Elkies28.K28Z000.datum425.translatedRoot
    Elkies28.K28Z000.datum423.exponent Elkies28.K28Z000.datum424.exponent Elkies28.K28Z000.datum425.exponent
    Elkies28.K28Z000.datum423.root Elkies28.K28Z000.datum424.root Elkies28.K28Z000.datum425.root
    47840 47841 47842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum423 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum423 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum423 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum424 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum424 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum424 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum425 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum425 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum425 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141647) =
      [(47840, 2), (47841, 2), (47842, 2)])

/-- Fully split scalar CSR row 141648, above 583801. -/
theorem row_141648 : ordinaryPi (FullData.A.row (141648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 583801) := ⟨Elkies28.K28Z000.datum429.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141648 : Fin 149155) 583801
    Elkies28.K28Z000.datum429.translatedRoot Elkies28.K28Z000.datum430.translatedRoot Elkies28.K28Z000.datum431.translatedRoot
    Elkies28.K28Z000.datum429.exponent Elkies28.K28Z000.datum430.exponent Elkies28.K28Z000.datum431.exponent
    Elkies28.K28Z000.datum429.root Elkies28.K28Z000.datum430.root Elkies28.K28Z000.datum431.root
    47846 47847 47848
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum429 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum429 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum429 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum430 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum430 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum430 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum431 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum431 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum431 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47848, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141648) =
      [(47846, 2), (47847, 2), (47848, 2)])

/-- Fully split scalar CSR row 141649, above 583969. -/
theorem row_141649 : ordinaryPi (FullData.A.row (141649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 583969) := ⟨Elkies28.K28Z000.datum437.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141649 : Fin 149155) 583969
    Elkies28.K28Z000.datum437.translatedRoot Elkies28.K28Z000.datum438.translatedRoot Elkies28.K28Z000.datum439.translatedRoot
    Elkies28.K28Z000.datum437.exponent Elkies28.K28Z000.datum438.exponent Elkies28.K28Z000.datum439.exponent
    Elkies28.K28Z000.datum437.root Elkies28.K28Z000.datum438.root Elkies28.K28Z000.datum439.root
    47854 47855 47856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum437 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum437 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum437 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum438 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum438 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum438 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum439 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum439 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum439 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141649) =
      [(47854, 2), (47855, 2), (47856, 2)])

/-- Fully split scalar CSR row 141650, above 583981. -/
theorem row_141650 : ordinaryPi (FullData.A.row (141650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 583981) := ⟨Elkies28.K28Z000.datum440.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141650 : Fin 149155) 583981
    Elkies28.K28Z000.datum440.translatedRoot Elkies28.K28Z000.datum441.translatedRoot Elkies28.K28Z000.datum442.translatedRoot
    Elkies28.K28Z000.datum440.exponent Elkies28.K28Z000.datum441.exponent Elkies28.K28Z000.datum442.exponent
    Elkies28.K28Z000.datum440.root Elkies28.K28Z000.datum441.root Elkies28.K28Z000.datum442.root
    47857 47858 47859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum440 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum440 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum440 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum441 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum441 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum441 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum442 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum442 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum442 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141650) =
      [(47857, 2), (47858, 2), (47859, 2)])

/-- Fully split scalar CSR row 141651, above 584303. -/
theorem row_141651 : ordinaryPi (FullData.A.row (141651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 584303) := ⟨Elkies28.K28Z000.datum456.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141651 : Fin 149155) 584303
    Elkies28.K28Z000.datum456.translatedRoot Elkies28.K28Z000.datum457.translatedRoot Elkies28.K28Z000.datum458.translatedRoot
    Elkies28.K28Z000.datum456.exponent Elkies28.K28Z000.datum457.exponent Elkies28.K28Z000.datum458.exponent
    Elkies28.K28Z000.datum456.root Elkies28.K28Z000.datum457.root Elkies28.K28Z000.datum458.root
    47873 47874 47875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum456 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum456 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum456 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum457 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum457 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum457 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum458 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum458 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum458 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141651) =
      [(47873, 2), (47874, 2), (47875, 2)])

/-- Fully split scalar CSR row 141652, above 584357. -/
theorem row_141652 : ordinaryPi (FullData.A.row (141652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 584357) := ⟨Elkies28.K28Z000.datum460.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141652 : Fin 149155) 584357
    Elkies28.K28Z000.datum460.translatedRoot Elkies28.K28Z000.datum461.translatedRoot Elkies28.K28Z000.datum462.translatedRoot
    Elkies28.K28Z000.datum460.exponent Elkies28.K28Z000.datum461.exponent Elkies28.K28Z000.datum462.exponent
    Elkies28.K28Z000.datum460.root Elkies28.K28Z000.datum461.root Elkies28.K28Z000.datum462.root
    47877 47878 47879
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum460 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum460 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum460 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum461 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum461 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum461 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum462 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum462 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum462 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47879, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141652) =
      [(47877, 2), (47878, 2), (47879, 2)])

/-- Fully split scalar CSR row 141653, above 584557. -/
theorem row_141653 : ordinaryPi (FullData.A.row (141653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 584557) := ⟨Elkies28.K28Z000.datum473.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141653 : Fin 149155) 584557
    Elkies28.K28Z000.datum473.translatedRoot Elkies28.K28Z000.datum474.translatedRoot Elkies28.K28Z000.datum475.translatedRoot
    Elkies28.K28Z000.datum473.exponent Elkies28.K28Z000.datum474.exponent Elkies28.K28Z000.datum475.exponent
    Elkies28.K28Z000.datum473.root Elkies28.K28Z000.datum474.root Elkies28.K28Z000.datum475.root
    47890 47891 47892
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum473 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum473 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum473 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum474 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum474 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum474 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum475 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum475 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum475 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47892, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141653) =
      [(47890, 2), (47891, 2), (47892, 2)])

/-- Fully split scalar CSR row 141654, above 584561. -/
theorem row_141654 : ordinaryPi (FullData.A.row (141654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 584561) := ⟨Elkies28.K28Z000.datum476.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141654 : Fin 149155) 584561
    Elkies28.K28Z000.datum476.translatedRoot Elkies28.K28Z000.datum477.translatedRoot Elkies28.K28Z000.datum478.translatedRoot
    Elkies28.K28Z000.datum476.exponent Elkies28.K28Z000.datum477.exponent Elkies28.K28Z000.datum478.exponent
    Elkies28.K28Z000.datum476.root Elkies28.K28Z000.datum477.root Elkies28.K28Z000.datum478.root
    47893 47894 47895
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum476 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum476 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum476 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum477 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum477 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum477 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum478 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum478 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum478 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47895, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141654) =
      [(47893, 2), (47894, 2), (47895, 2)])

/-- Fully split scalar CSR row 141655, above 584587. -/
theorem row_141655 : ordinaryPi (FullData.A.row (141655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 584587) := ⟨Elkies28.K28Z000.datum479.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141655 : Fin 149155) 584587
    Elkies28.K28Z000.datum479.translatedRoot Elkies28.K28Z000.datum480.translatedRoot Elkies28.K28Z000.datum481.translatedRoot
    Elkies28.K28Z000.datum479.exponent Elkies28.K28Z000.datum480.exponent Elkies28.K28Z000.datum481.exponent
    Elkies28.K28Z000.datum479.root Elkies28.K28Z000.datum480.root Elkies28.K28Z000.datum481.root
    47896 47897 47898
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum479 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum479 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum479 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum480 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum480 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum480 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum481 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum481 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum481 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47898, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141655) =
      [(47896, 2), (47897, 2), (47898, 2)])

/-- Fully split scalar CSR row 141656, above 584777. -/
theorem row_141656 : ordinaryPi (FullData.A.row (141656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 584777) := ⟨Elkies28.K28Z000.datum492.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141656 : Fin 149155) 584777
    Elkies28.K28Z000.datum492.translatedRoot Elkies28.K28Z000.datum493.translatedRoot Elkies28.K28Z000.datum494.translatedRoot
    Elkies28.K28Z000.datum492.exponent Elkies28.K28Z000.datum493.exponent Elkies28.K28Z000.datum494.exponent
    Elkies28.K28Z000.datum492.root Elkies28.K28Z000.datum493.root Elkies28.K28Z000.datum494.root
    47909 47910 47911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum492 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum492 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum492 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum493 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum493 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum493 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum494 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum494 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum494 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141656) =
      [(47909, 2), (47910, 2), (47911, 2)])

/-- Fully split scalar CSR row 141657, above 584863. -/
theorem row_141657 : ordinaryPi (FullData.A.row (141657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 584863) := ⟨Elkies28.K28Z000.datum499.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141657 : Fin 149155) 584863
    Elkies28.K28Z000.datum499.translatedRoot Elkies28.K28Z000.datum500.translatedRoot Elkies28.K28Z000.datum501.translatedRoot
    Elkies28.K28Z000.datum499.exponent Elkies28.K28Z000.datum500.exponent Elkies28.K28Z000.datum501.exponent
    Elkies28.K28Z000.datum499.root Elkies28.K28Z000.datum500.root Elkies28.K28Z000.datum501.root
    47916 47917 47918
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum499 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum499 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum499 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum500 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum500 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum500 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum501 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum501 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum501 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47918, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141657) =
      [(47916, 2), (47917, 2), (47918, 2)])

/-- Fully split scalar CSR row 141658, above 584951. -/
theorem row_141658 : ordinaryPi (FullData.A.row (141658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 584951) := ⟨Elkies28.K28Z000.datum507.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141658 : Fin 149155) 584951
    Elkies28.K28Z000.datum507.translatedRoot Elkies28.K28Z000.datum508.translatedRoot Elkies28.K28Z000.datum509.translatedRoot
    Elkies28.K28Z000.datum507.exponent Elkies28.K28Z000.datum508.exponent Elkies28.K28Z000.datum509.exponent
    Elkies28.K28Z000.datum507.root Elkies28.K28Z000.datum508.root Elkies28.K28Z000.datum509.root
    47924 47925 47926
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum507 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum507 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum507 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum508 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum508 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum508 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum509 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum509 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum509 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47926, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141658) =
      [(47924, 2), (47925, 2), (47926, 2)])

/-- Fully split scalar CSR row 141659, above 585049. -/
theorem row_141659 : ordinaryPi (FullData.A.row (141659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 585049) := ⟨Elkies28.K28Z000.datum516.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141659 : Fin 149155) 585049
    Elkies28.K28Z000.datum516.translatedRoot Elkies28.K28Z000.datum517.translatedRoot Elkies28.K28Z000.datum518.translatedRoot
    Elkies28.K28Z000.datum516.exponent Elkies28.K28Z000.datum517.exponent Elkies28.K28Z000.datum518.exponent
    Elkies28.K28Z000.datum516.root Elkies28.K28Z000.datum517.root Elkies28.K28Z000.datum518.root
    47933 47934 47935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum516 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum516 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum516 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum517 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum517 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum517 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum518 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum518 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum518 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141659) =
      [(47933, 2), (47934, 2), (47935, 2)])

/-- Fully split scalar CSR row 141660, above 585107. -/
theorem row_141660 : ordinaryPi (FullData.A.row (141660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 585107) := ⟨Elkies28.K28Z000.datum522.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141660 : Fin 149155) 585107
    Elkies28.K28Z000.datum522.translatedRoot Elkies28.K28Z000.datum523.translatedRoot Elkies28.K28Z000.datum524.translatedRoot
    Elkies28.K28Z000.datum522.exponent Elkies28.K28Z000.datum523.exponent Elkies28.K28Z000.datum524.exponent
    Elkies28.K28Z000.datum522.root Elkies28.K28Z000.datum523.root Elkies28.K28Z000.datum524.root
    47939 47940 47941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum522 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum522 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum522 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum523 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum523 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum523 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum524 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum524 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum524 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141660) =
      [(47939, 2), (47940, 2), (47941, 2)])

/-- Fully split scalar CSR row 141661, above 585289. -/
theorem row_141661 : ordinaryPi (FullData.A.row (141661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 585289) := ⟨Elkies28.K28Z000.datum531.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141661 : Fin 149155) 585289
    Elkies28.K28Z000.datum531.translatedRoot Elkies28.K28Z000.datum532.translatedRoot Elkies28.K28Z000.datum533.translatedRoot
    Elkies28.K28Z000.datum531.exponent Elkies28.K28Z000.datum532.exponent Elkies28.K28Z000.datum533.exponent
    Elkies28.K28Z000.datum531.root Elkies28.K28Z000.datum532.root Elkies28.K28Z000.datum533.root
    47948 47949 47950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum531 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum531 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum531 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum532 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum532 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum532 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum533 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum533 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum533 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141661) =
      [(47948, 2), (47949, 2), (47950, 2)])

/-- Fully split scalar CSR row 141662, above 585493. -/
theorem row_141662 : ordinaryPi (FullData.A.row (141662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 585493) := ⟨Elkies28.K28Z000.datum542.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141662 : Fin 149155) 585493
    Elkies28.K28Z000.datum542.translatedRoot Elkies28.K28Z000.datum543.translatedRoot Elkies28.K28Z000.datum544.translatedRoot
    Elkies28.K28Z000.datum542.exponent Elkies28.K28Z000.datum543.exponent Elkies28.K28Z000.datum544.exponent
    Elkies28.K28Z000.datum542.root Elkies28.K28Z000.datum543.root Elkies28.K28Z000.datum544.root
    47959 47960 47961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum542 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum542 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum542 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum543 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum543 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum543 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum544 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum544 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum544 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141662) =
      [(47959, 2), (47960, 2), (47961, 2)])

/-- Fully split scalar CSR row 141663, above 585601. -/
theorem row_141663 : ordinaryPi (FullData.A.row (141663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 585601) := ⟨Elkies28.K28Z000.datum550.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141663 : Fin 149155) 585601
    Elkies28.K28Z000.datum550.translatedRoot Elkies28.K28Z000.datum551.translatedRoot Elkies28.K28Z000.datum552.translatedRoot
    Elkies28.K28Z000.datum550.exponent Elkies28.K28Z000.datum551.exponent Elkies28.K28Z000.datum552.exponent
    Elkies28.K28Z000.datum550.root Elkies28.K28Z000.datum551.root Elkies28.K28Z000.datum552.root
    47967 47968 47969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum550 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum550 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum550 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum551 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum551 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum551 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum552 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum552 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum552 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141663) =
      [(47967, 2), (47968, 2), (47969, 2)])

/-- Fully split scalar CSR row 141664, above 585727. -/
theorem row_141664 : ordinaryPi (FullData.A.row (141664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 585727) := ⟨Elkies28.K28Z000.datum556.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141664 : Fin 149155) 585727
    Elkies28.K28Z000.datum556.translatedRoot Elkies28.K28Z000.datum557.translatedRoot Elkies28.K28Z000.datum558.translatedRoot
    Elkies28.K28Z000.datum556.exponent Elkies28.K28Z000.datum557.exponent Elkies28.K28Z000.datum558.exponent
    Elkies28.K28Z000.datum556.root Elkies28.K28Z000.datum557.root Elkies28.K28Z000.datum558.root
    47973 47974 47975
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum556 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum556 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum556 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum557 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum557 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum557 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum558 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum558 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum558 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47975, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141664) =
      [(47973, 2), (47974, 2), (47975, 2)])

/-- Fully split scalar CSR row 141665, above 585733. -/
theorem row_141665 : ordinaryPi (FullData.A.row (141665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 585733) := ⟨Elkies28.K28Z000.datum559.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141665 : Fin 149155) 585733
    Elkies28.K28Z000.datum559.translatedRoot Elkies28.K28Z000.datum560.translatedRoot Elkies28.K28Z000.datum561.translatedRoot
    Elkies28.K28Z000.datum559.exponent Elkies28.K28Z000.datum560.exponent Elkies28.K28Z000.datum561.exponent
    Elkies28.K28Z000.datum559.root Elkies28.K28Z000.datum560.root Elkies28.K28Z000.datum561.root
    47976 47977 47978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum559 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum559 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum559 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum560 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum560 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum560 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum561 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum561 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum561 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141665) =
      [(47976, 2), (47977, 2), (47978, 2)])

/-- Fully split scalar CSR row 141666, above 585799. -/
theorem row_141666 : ordinaryPi (FullData.A.row (141666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 585799) := ⟨Elkies28.K28Z000.datum565.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141666 : Fin 149155) 585799
    Elkies28.K28Z000.datum565.translatedRoot Elkies28.K28Z000.datum566.translatedRoot Elkies28.K28Z000.datum567.translatedRoot
    Elkies28.K28Z000.datum565.exponent Elkies28.K28Z000.datum566.exponent Elkies28.K28Z000.datum567.exponent
    Elkies28.K28Z000.datum565.root Elkies28.K28Z000.datum566.root Elkies28.K28Z000.datum567.root
    47982 47983 47984
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum565 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum565 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum565 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum566 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum566 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum566 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum567 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum567 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum567 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47984, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141666) =
      [(47982, 2), (47983, 2), (47984, 2)])

/-- Fully split scalar CSR row 141667, above 585913. -/
theorem row_141667 : ordinaryPi (FullData.A.row (141667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 585913) := ⟨Elkies28.K28Z000.datum576.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141667 : Fin 149155) 585913
    Elkies28.K28Z000.datum576.translatedRoot Elkies28.K28Z000.datum577.translatedRoot Elkies28.K28Z000.datum578.translatedRoot
    Elkies28.K28Z000.datum576.exponent Elkies28.K28Z000.datum577.exponent Elkies28.K28Z000.datum578.exponent
    Elkies28.K28Z000.datum576.root Elkies28.K28Z000.datum577.root Elkies28.K28Z000.datum578.root
    47993 47994 47995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum576 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum576 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum576 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum577 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum577 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum577 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum578 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum578 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum578 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141667) =
      [(47993, 2), (47994, 2), (47995, 2)])

/-- Fully split scalar CSR row 141668, above 586037. -/
theorem row_141668 : ordinaryPi (FullData.A.row (141668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 586037) := ⟨Elkies28.K28Z000.datum584.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141668 : Fin 149155) 586037
    Elkies28.K28Z000.datum584.translatedRoot Elkies28.K28Z000.datum585.translatedRoot Elkies28.K28Z000.datum586.translatedRoot
    Elkies28.K28Z000.datum584.exponent Elkies28.K28Z000.datum585.exponent Elkies28.K28Z000.datum586.exponent
    Elkies28.K28Z000.datum584.root Elkies28.K28Z000.datum585.root Elkies28.K28Z000.datum586.root
    48001 48002 48003
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum584 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum584 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum584 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum585 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum585 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum585 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum586 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum586 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum586 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48003, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141668) =
      [(48001, 2), (48002, 2), (48003, 2)])

/-- Fully split scalar CSR row 141669, above 586087. -/
theorem row_141669 : ordinaryPi (FullData.A.row (141669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 586087) := ⟨Elkies28.K28Z000.datum590.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141669 : Fin 149155) 586087
    Elkies28.K28Z000.datum590.translatedRoot Elkies28.K28Z000.datum591.translatedRoot Elkies28.K28Z000.datum592.translatedRoot
    Elkies28.K28Z000.datum590.exponent Elkies28.K28Z000.datum591.exponent Elkies28.K28Z000.datum592.exponent
    Elkies28.K28Z000.datum590.root Elkies28.K28Z000.datum591.root Elkies28.K28Z000.datum592.root
    48007 48008 48009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum590 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum590 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum590 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum591 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum591 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum591 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum592 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum592 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum592 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141669) =
      [(48007, 2), (48008, 2), (48009, 2)])

/-- Fully split scalar CSR row 141670, above 586213. -/
theorem row_141670 : ordinaryPi (FullData.A.row (141670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 586213) := ⟨Elkies28.K28Z000.datum599.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141670 : Fin 149155) 586213
    Elkies28.K28Z000.datum599.translatedRoot Elkies28.K28Z000.datum600.translatedRoot Elkies28.K28Z000.datum601.translatedRoot
    Elkies28.K28Z000.datum599.exponent Elkies28.K28Z000.datum600.exponent Elkies28.K28Z000.datum601.exponent
    Elkies28.K28Z000.datum599.root Elkies28.K28Z000.datum600.root Elkies28.K28Z000.datum601.root
    48016 48017 48018
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum599 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum599 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum599 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum600 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum600 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum600 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum601 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum601 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum601 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48018, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141670) =
      [(48016, 2), (48017, 2), (48018, 2)])

/-- Fully split scalar CSR row 141671, above 586277. -/
theorem row_141671 : ordinaryPi (FullData.A.row (141671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 586277) := ⟨Elkies28.K28Z000.datum604.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141671 : Fin 149155) 586277
    Elkies28.K28Z000.datum604.translatedRoot Elkies28.K28Z000.datum605.translatedRoot Elkies28.K28Z000.datum606.translatedRoot
    Elkies28.K28Z000.datum604.exponent Elkies28.K28Z000.datum605.exponent Elkies28.K28Z000.datum606.exponent
    Elkies28.K28Z000.datum604.root Elkies28.K28Z000.datum605.root Elkies28.K28Z000.datum606.root
    48021 48022 48023
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum604 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum604 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum604 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum605 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum605 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum605 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum606 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum606 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum606 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48023, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141671) =
      [(48021, 2), (48022, 2), (48023, 2)])

/-- Fully split scalar CSR row 141672, above 586361. -/
theorem row_141672 : ordinaryPi (FullData.A.row (141672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 586361) := ⟨Elkies28.K28Z000.datum610.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141672 : Fin 149155) 586361
    Elkies28.K28Z000.datum610.translatedRoot Elkies28.K28Z000.datum611.translatedRoot Elkies28.K28Z000.datum612.translatedRoot
    Elkies28.K28Z000.datum610.exponent Elkies28.K28Z000.datum611.exponent Elkies28.K28Z000.datum612.exponent
    Elkies28.K28Z000.datum610.root Elkies28.K28Z000.datum611.root Elkies28.K28Z000.datum612.root
    48027 48028 48029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum610 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum610 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum610 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum611 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum611 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum611 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum612 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum612 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum612 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141672) =
      [(48027, 2), (48028, 2), (48029, 2)])

/-- Fully split scalar CSR row 141673, above 586567. -/
theorem row_141673 : ordinaryPi (FullData.A.row (141673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 586567) := ⟨Elkies28.K28Z000.datum623.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141673 : Fin 149155) 586567
    Elkies28.K28Z000.datum623.translatedRoot Elkies28.K28Z000.datum624.translatedRoot Elkies28.K28Z000.datum625.translatedRoot
    Elkies28.K28Z000.datum623.exponent Elkies28.K28Z000.datum624.exponent Elkies28.K28Z000.datum625.exponent
    Elkies28.K28Z000.datum623.root Elkies28.K28Z000.datum624.root Elkies28.K28Z000.datum625.root
    48040 48041 48042
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum623 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum623 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum623 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum624 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum624 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum624 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum625 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum625 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum625 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48042, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141673) =
      [(48040, 2), (48041, 2), (48042, 2)])

/-- Fully split scalar CSR row 141674, above 586577. -/
theorem row_141674 : ordinaryPi (FullData.A.row (141674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 586577) := ⟨Elkies28.K28Z000.datum626.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141674 : Fin 149155) 586577
    Elkies28.K28Z000.datum626.translatedRoot Elkies28.K28Z000.datum627.translatedRoot Elkies28.K28Z000.datum628.translatedRoot
    Elkies28.K28Z000.datum626.exponent Elkies28.K28Z000.datum627.exponent Elkies28.K28Z000.datum628.exponent
    Elkies28.K28Z000.datum626.root Elkies28.K28Z000.datum627.root Elkies28.K28Z000.datum628.root
    48043 48044 48045
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum626 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum626 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum626 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum627 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum627 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum627 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum628 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum628 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum628 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48045, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141674) =
      [(48043, 2), (48044, 2), (48045, 2)])

/-- Fully split scalar CSR row 141675, above 586603. -/
theorem row_141675 : ordinaryPi (FullData.A.row (141675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 586603) := ⟨Elkies28.K28Z000.datum630.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141675 : Fin 149155) 586603
    Elkies28.K28Z000.datum630.translatedRoot Elkies28.K28Z000.datum631.translatedRoot Elkies28.K28Z000.datum632.translatedRoot
    Elkies28.K28Z000.datum630.exponent Elkies28.K28Z000.datum631.exponent Elkies28.K28Z000.datum632.exponent
    Elkies28.K28Z000.datum630.root Elkies28.K28Z000.datum631.root Elkies28.K28Z000.datum632.root
    48047 48048 48049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum630 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum630 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum630 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum631 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum631 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum631 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum632 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum632 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum632 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141675) =
      [(48047, 2), (48048, 2), (48049, 2)])

/-- Fully split scalar CSR row 141676, above 586627. -/
theorem row_141676 : ordinaryPi (FullData.A.row (141676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 586627) := ⟨Elkies28.K28Z000.datum634.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141676 : Fin 149155) 586627
    Elkies28.K28Z000.datum634.translatedRoot Elkies28.K28Z000.datum635.translatedRoot Elkies28.K28Z000.datum636.translatedRoot
    Elkies28.K28Z000.datum634.exponent Elkies28.K28Z000.datum635.exponent Elkies28.K28Z000.datum636.exponent
    Elkies28.K28Z000.datum634.root Elkies28.K28Z000.datum635.root Elkies28.K28Z000.datum636.root
    48051 48052 48053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum634 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum634 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum634 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum635 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum635 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum635 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum636 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum636 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum636 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141676) =
      [(48051, 2), (48052, 2), (48053, 2)])

/-- Fully split scalar CSR row 141677, above 586667. -/
theorem row_141677 : ordinaryPi (FullData.A.row (141677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 586667) := ⟨Elkies28.K28Z000.datum638.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141677 : Fin 149155) 586667
    Elkies28.K28Z000.datum638.translatedRoot Elkies28.K28Z000.datum639.translatedRoot Elkies28.K28Z000.datum640.translatedRoot
    Elkies28.K28Z000.datum638.exponent Elkies28.K28Z000.datum639.exponent Elkies28.K28Z000.datum640.exponent
    Elkies28.K28Z000.datum638.root Elkies28.K28Z000.datum639.root Elkies28.K28Z000.datum640.root
    48055 48056 48057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum638 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum638 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum638 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum639 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum639 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum639 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum640 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum640 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum640 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141677) =
      [(48055, 2), (48056, 2), (48057, 2)])

/-- Fully split scalar CSR row 141678, above 586679. -/
theorem row_141678 : ordinaryPi (FullData.A.row (141678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 586679) := ⟨Elkies28.K28Z000.datum641.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141678 : Fin 149155) 586679
    Elkies28.K28Z000.datum641.translatedRoot Elkies28.K28Z000.datum642.translatedRoot Elkies28.K28Z000.datum643.translatedRoot
    Elkies28.K28Z000.datum641.exponent Elkies28.K28Z000.datum642.exponent Elkies28.K28Z000.datum643.exponent
    Elkies28.K28Z000.datum641.root Elkies28.K28Z000.datum642.root Elkies28.K28Z000.datum643.root
    48058 48059 48060
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum641 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum641 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum641 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum642 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum642 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum642 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum643 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum643 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum643 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48060, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141678) =
      [(48058, 2), (48059, 2), (48060, 2)])

/-- Fully split scalar CSR row 141679, above 586819. -/
theorem row_141679 : ordinaryPi (FullData.A.row (141679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 586819) := ⟨Elkies28.K28Z000.datum649.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141679 : Fin 149155) 586819
    Elkies28.K28Z000.datum649.translatedRoot Elkies28.K28Z000.datum650.translatedRoot Elkies28.K28Z000.datum651.translatedRoot
    Elkies28.K28Z000.datum649.exponent Elkies28.K28Z000.datum650.exponent Elkies28.K28Z000.datum651.exponent
    Elkies28.K28Z000.datum649.root Elkies28.K28Z000.datum650.root Elkies28.K28Z000.datum651.root
    48066 48067 48068
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum649 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum649 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum649 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum650 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum650 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum650 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum651 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum651 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum651 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48068, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141679) =
      [(48066, 2), (48067, 2), (48068, 2)])

/-- Fully split scalar CSR row 141680, above 586871. -/
theorem row_141680 : ordinaryPi (FullData.A.row (141680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 586871) := ⟨Elkies28.K28Z000.datum652.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141680 : Fin 149155) 586871
    Elkies28.K28Z000.datum652.translatedRoot Elkies28.K28Z000.datum653.translatedRoot Elkies28.K28Z000.datum654.translatedRoot
    Elkies28.K28Z000.datum652.exponent Elkies28.K28Z000.datum653.exponent Elkies28.K28Z000.datum654.exponent
    Elkies28.K28Z000.datum652.root Elkies28.K28Z000.datum653.root Elkies28.K28Z000.datum654.root
    48069 48070 48071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum652 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum652 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum652 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum653 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum653 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum653 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum654 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum654 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum654 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141680) =
      [(48069, 2), (48070, 2), (48071, 2)])

/-- Fully split scalar CSR row 141681, above 586981. -/
theorem row_141681 : ordinaryPi (FullData.A.row (141681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 586981) := ⟨Elkies28.K28Z000.datum662.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141681 : Fin 149155) 586981
    Elkies28.K28Z000.datum662.translatedRoot Elkies28.K28Z000.datum663.translatedRoot Elkies28.K28Z000.datum664.translatedRoot
    Elkies28.K28Z000.datum662.exponent Elkies28.K28Z000.datum663.exponent Elkies28.K28Z000.datum664.exponent
    Elkies28.K28Z000.datum662.root Elkies28.K28Z000.datum663.root Elkies28.K28Z000.datum664.root
    48079 48080 48081
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum662 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum662 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum662 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum663 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum663 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum663 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum664 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum664 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum664 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48081, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141681) =
      [(48079, 2), (48080, 2), (48081, 2)])

/-- Fully split scalar CSR row 141682, above 587051. -/
theorem row_141682 : ordinaryPi (FullData.A.row (141682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587051) := ⟨Elkies28.K28Z000.datum667.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141682 : Fin 149155) 587051
    Elkies28.K28Z000.datum667.translatedRoot Elkies28.K28Z000.datum668.translatedRoot Elkies28.K28Z000.datum669.translatedRoot
    Elkies28.K28Z000.datum667.exponent Elkies28.K28Z000.datum668.exponent Elkies28.K28Z000.datum669.exponent
    Elkies28.K28Z000.datum667.root Elkies28.K28Z000.datum668.root Elkies28.K28Z000.datum669.root
    48084 48085 48086
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum667 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum667 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum667 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum668 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum668 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum668 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum669 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum669 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum669 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48086, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141682) =
      [(48084, 2), (48085, 2), (48086, 2)])

/-- Fully split scalar CSR row 141683, above 587173. -/
theorem row_141683 : ordinaryPi (FullData.A.row (141683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587173) := ⟨Elkies28.K28Z000.datum679.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141683 : Fin 149155) 587173
    Elkies28.K28Z000.datum679.translatedRoot Elkies28.K28Z000.datum680.translatedRoot Elkies28.K28Z000.datum681.translatedRoot
    Elkies28.K28Z000.datum679.exponent Elkies28.K28Z000.datum680.exponent Elkies28.K28Z000.datum681.exponent
    Elkies28.K28Z000.datum679.root Elkies28.K28Z000.datum680.root Elkies28.K28Z000.datum681.root
    48096 48097 48098
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum679 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum679 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum679 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum680 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum680 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum680 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum681 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum681 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum681 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48098, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141683) =
      [(48096, 2), (48097, 2), (48098, 2)])

/-- Fully split scalar CSR row 141684, above 587263. -/
theorem row_141684 : ordinaryPi (FullData.A.row (141684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587263) := ⟨Elkies28.K28Z000.datum684.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141684 : Fin 149155) 587263
    Elkies28.K28Z000.datum684.translatedRoot Elkies28.K28Z000.datum685.translatedRoot Elkies28.K28Z000.datum686.translatedRoot
    Elkies28.K28Z000.datum684.exponent Elkies28.K28Z000.datum685.exponent Elkies28.K28Z000.datum686.exponent
    Elkies28.K28Z000.datum684.root Elkies28.K28Z000.datum685.root Elkies28.K28Z000.datum686.root
    48101 48102 48103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum684 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum684 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum684 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum685 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum685 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum685 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum686 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum686 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum686 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141684) =
      [(48101, 2), (48102, 2), (48103, 2)])

/-- Fully split scalar CSR row 141685, above 587467. -/
theorem row_141685 : ordinaryPi (FullData.A.row (141685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587467) := ⟨Elkies28.K28Z000.datum695.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141685 : Fin 149155) 587467
    Elkies28.K28Z000.datum695.translatedRoot Elkies28.K28Z000.datum696.translatedRoot Elkies28.K28Z000.datum697.translatedRoot
    Elkies28.K28Z000.datum695.exponent Elkies28.K28Z000.datum696.exponent Elkies28.K28Z000.datum697.exponent
    Elkies28.K28Z000.datum695.root Elkies28.K28Z000.datum696.root Elkies28.K28Z000.datum697.root
    48112 48113 48114
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum695 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum695 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum695 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum696 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum696 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum696 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum697 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum697 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum697 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48114, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141685) =
      [(48112, 2), (48113, 2), (48114, 2)])

/-- Fully split scalar CSR row 141686, above 587599. -/
theorem row_141686 : ordinaryPi (FullData.A.row (141686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587599) := ⟨Elkies28.K28Z000.datum702.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141686 : Fin 149155) 587599
    Elkies28.K28Z000.datum702.translatedRoot Elkies28.K28Z000.datum703.translatedRoot Elkies28.K28Z000.datum704.translatedRoot
    Elkies28.K28Z000.datum702.exponent Elkies28.K28Z000.datum703.exponent Elkies28.K28Z000.datum704.exponent
    Elkies28.K28Z000.datum702.root Elkies28.K28Z000.datum703.root Elkies28.K28Z000.datum704.root
    48119 48120 48121
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum702 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum702 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum702 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum703 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum703 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum703 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum704 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum704 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum704 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48121, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141686) =
      [(48119, 2), (48120, 2), (48121, 2)])

/-- Fully split scalar CSR row 141687, above 587603. -/
theorem row_141687 : ordinaryPi (FullData.A.row (141687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587603) := ⟨Elkies28.K28Z000.datum705.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141687 : Fin 149155) 587603
    Elkies28.K28Z000.datum705.translatedRoot Elkies28.K28Z000.datum706.translatedRoot Elkies28.K28Z000.datum707.translatedRoot
    Elkies28.K28Z000.datum705.exponent Elkies28.K28Z000.datum706.exponent Elkies28.K28Z000.datum707.exponent
    Elkies28.K28Z000.datum705.root Elkies28.K28Z000.datum706.root Elkies28.K28Z000.datum707.root
    48122 48123 48124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum705 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum705 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum705 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum706 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum706 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum706 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum707 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum707 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum707 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141687) =
      [(48122, 2), (48123, 2), (48124, 2)])

/-- Fully split scalar CSR row 141688, above 587621. -/
theorem row_141688 : ordinaryPi (FullData.A.row (141688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587621) := ⟨Elkies28.K28Z000.datum709.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141688 : Fin 149155) 587621
    Elkies28.K28Z000.datum709.translatedRoot Elkies28.K28Z000.datum710.translatedRoot Elkies28.K28Z000.datum711.translatedRoot
    Elkies28.K28Z000.datum709.exponent Elkies28.K28Z000.datum710.exponent Elkies28.K28Z000.datum711.exponent
    Elkies28.K28Z000.datum709.root Elkies28.K28Z000.datum710.root Elkies28.K28Z000.datum711.root
    48126 48127 48128
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum709 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum709 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum709 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum710 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum710 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum710 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum711 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum711 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum711 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48128, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141688) =
      [(48126, 2), (48127, 2), (48128, 2)])

/-- Fully split scalar CSR row 141689, above 587623. -/
theorem row_141689 : ordinaryPi (FullData.A.row (141689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587623) := ⟨Elkies28.K28Z000.datum712.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141689 : Fin 149155) 587623
    Elkies28.K28Z000.datum712.translatedRoot Elkies28.K28Z000.datum713.translatedRoot Elkies28.K28Z000.datum714.translatedRoot
    Elkies28.K28Z000.datum712.exponent Elkies28.K28Z000.datum713.exponent Elkies28.K28Z000.datum714.exponent
    Elkies28.K28Z000.datum712.root Elkies28.K28Z000.datum713.root Elkies28.K28Z000.datum714.root
    48129 48130 48131
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum712 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum712 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum712 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum713 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum713 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum713 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum714 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum714 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum714 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48131, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141689) =
      [(48129, 2), (48130, 2), (48131, 2)])

/-- Fully split scalar CSR row 141690, above 587711. -/
theorem row_141690 : ordinaryPi (FullData.A.row (141690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587711) := ⟨Elkies28.K28Z000.datum720.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141690 : Fin 149155) 587711
    Elkies28.K28Z000.datum720.translatedRoot Elkies28.K28Z000.datum721.translatedRoot Elkies28.K28Z000.datum722.translatedRoot
    Elkies28.K28Z000.datum720.exponent Elkies28.K28Z000.datum721.exponent Elkies28.K28Z000.datum722.exponent
    Elkies28.K28Z000.datum720.root Elkies28.K28Z000.datum721.root Elkies28.K28Z000.datum722.root
    48137 48138 48139
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum720 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum720 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum720 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum721 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum721 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum721 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum722 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum722 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum722 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48139, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141690) =
      [(48137, 2), (48138, 2), (48139, 2)])

/-- Fully split scalar CSR row 141691, above 587753. -/
theorem row_141691 : ordinaryPi (FullData.A.row (141691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587753) := ⟨Elkies28.K28Z000.datum727.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141691 : Fin 149155) 587753
    Elkies28.K28Z000.datum727.translatedRoot Elkies28.K28Z000.datum728.translatedRoot Elkies28.K28Z000.datum729.translatedRoot
    Elkies28.K28Z000.datum727.exponent Elkies28.K28Z000.datum728.exponent Elkies28.K28Z000.datum729.exponent
    Elkies28.K28Z000.datum727.root Elkies28.K28Z000.datum728.root Elkies28.K28Z000.datum729.root
    48144 48145 48146
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum727 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum727 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum727 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum728 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum728 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum728 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum729 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum729 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum729 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48146, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141691) =
      [(48144, 2), (48145, 2), (48146, 2)])

/-- Fully split scalar CSR row 141692, above 587833. -/
theorem row_141692 : ordinaryPi (FullData.A.row (141692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587833) := ⟨Elkies28.K28Z000.datum734.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141692 : Fin 149155) 587833
    Elkies28.K28Z000.datum734.translatedRoot Elkies28.K28Z000.datum735.translatedRoot Elkies28.K28Z000.datum736.translatedRoot
    Elkies28.K28Z000.datum734.exponent Elkies28.K28Z000.datum735.exponent Elkies28.K28Z000.datum736.exponent
    Elkies28.K28Z000.datum734.root Elkies28.K28Z000.datum735.root Elkies28.K28Z000.datum736.root
    48151 48152 48153
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum734 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum734 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum734 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum735 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum735 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum735 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum736 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum736 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum736 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48153, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141692) =
      [(48151, 2), (48152, 2), (48153, 2)])

/-- Fully split scalar CSR row 141693, above 587891. -/
theorem row_141693 : ordinaryPi (FullData.A.row (141693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587891) := ⟨Elkies28.K28Z000.datum740.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141693 : Fin 149155) 587891
    Elkies28.K28Z000.datum740.translatedRoot Elkies28.K28Z000.datum741.translatedRoot Elkies28.K28Z000.datum742.translatedRoot
    Elkies28.K28Z000.datum740.exponent Elkies28.K28Z000.datum741.exponent Elkies28.K28Z000.datum742.exponent
    Elkies28.K28Z000.datum740.root Elkies28.K28Z000.datum741.root Elkies28.K28Z000.datum742.root
    48157 48158 48159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum740 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum740 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum740 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum741 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum741 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum741 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum742 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum742 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum742 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141693) =
      [(48157, 2), (48158, 2), (48159, 2)])

/-- Fully split scalar CSR row 141694, above 587897. -/
theorem row_141694 : ordinaryPi (FullData.A.row (141694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587897) := ⟨Elkies28.K28Z000.datum743.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141694 : Fin 149155) 587897
    Elkies28.K28Z000.datum743.translatedRoot Elkies28.K28Z000.datum744.translatedRoot Elkies28.K28Z000.datum745.translatedRoot
    Elkies28.K28Z000.datum743.exponent Elkies28.K28Z000.datum744.exponent Elkies28.K28Z000.datum745.exponent
    Elkies28.K28Z000.datum743.root Elkies28.K28Z000.datum744.root Elkies28.K28Z000.datum745.root
    48160 48161 48162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum743 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum743 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum743 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum744 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum744 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum744 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum745 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum745 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum745 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141694) =
      [(48160, 2), (48161, 2), (48162, 2)])

/-- Fully split scalar CSR row 141695, above 587947. -/
theorem row_141695 : ordinaryPi (FullData.A.row (141695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587947) := ⟨Elkies28.K28Z000.datum746.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141695 : Fin 149155) 587947
    Elkies28.K28Z000.datum746.translatedRoot Elkies28.K28Z000.datum747.translatedRoot Elkies28.K28Z000.datum748.translatedRoot
    Elkies28.K28Z000.datum746.exponent Elkies28.K28Z000.datum747.exponent Elkies28.K28Z000.datum748.exponent
    Elkies28.K28Z000.datum746.root Elkies28.K28Z000.datum747.root Elkies28.K28Z000.datum748.root
    48163 48164 48165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum746 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum746 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum746 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum747 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum747 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum747 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum748 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum748 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum748 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141695) =
      [(48163, 2), (48164, 2), (48165, 2)])

/-- Fully split scalar CSR row 141696, above 587971. -/
theorem row_141696 : ordinaryPi (FullData.A.row (141696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587971) := ⟨Elkies28.K28Z000.datum751.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141696 : Fin 149155) 587971
    Elkies28.K28Z000.datum751.translatedRoot Elkies28.K28Z000.datum752.translatedRoot Elkies28.K28Z000.datum753.translatedRoot
    Elkies28.K28Z000.datum751.exponent Elkies28.K28Z000.datum752.exponent Elkies28.K28Z000.datum753.exponent
    Elkies28.K28Z000.datum751.root Elkies28.K28Z000.datum752.root Elkies28.K28Z000.datum753.root
    48168 48169 48170
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum751 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum751 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum751 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum752 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum752 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum752 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum753 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum753 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum753 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48170, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141696) =
      [(48168, 2), (48169, 2), (48170, 2)])

/-- Fully split scalar CSR row 141697, above 587989. -/
theorem row_141697 : ordinaryPi (FullData.A.row (141697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 587989) := ⟨Elkies28.K28Z000.datum755.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141697 : Fin 149155) 587989
    Elkies28.K28Z000.datum755.translatedRoot Elkies28.K28Z000.datum756.translatedRoot Elkies28.K28Z000.datum757.translatedRoot
    Elkies28.K28Z000.datum755.exponent Elkies28.K28Z000.datum756.exponent Elkies28.K28Z000.datum757.exponent
    Elkies28.K28Z000.datum755.root Elkies28.K28Z000.datum756.root Elkies28.K28Z000.datum757.root
    48172 48173 48174
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum755 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum755 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum755 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum756 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum756 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum756 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum757 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum757 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum757 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48174, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141697) =
      [(48172, 2), (48173, 2), (48174, 2)])

/-- Fully split scalar CSR row 141698, above 588131. -/
theorem row_141698 : ordinaryPi (FullData.A.row (141698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 588131) := ⟨Elkies28.K28Z000.datum763.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141698 : Fin 149155) 588131
    Elkies28.K28Z000.datum763.translatedRoot Elkies28.K28Z000.datum764.translatedRoot Elkies28.K28Z000.datum765.translatedRoot
    Elkies28.K28Z000.datum763.exponent Elkies28.K28Z000.datum764.exponent Elkies28.K28Z000.datum765.exponent
    Elkies28.K28Z000.datum763.root Elkies28.K28Z000.datum764.root Elkies28.K28Z000.datum765.root
    48180 48181 48182
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum763 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum763 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum763 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum764 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum764 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum764 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum765 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum765 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum765 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48182, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141698) =
      [(48180, 2), (48181, 2), (48182, 2)])

/-- Fully split scalar CSR row 141699, above 588383. -/
theorem row_141699 : ordinaryPi (FullData.A.row (141699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 588383) := ⟨Elkies28.K28Z000.datum778.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141699 : Fin 149155) 588383
    Elkies28.K28Z000.datum778.translatedRoot Elkies28.K28Z000.datum779.translatedRoot Elkies28.K28Z000.datum780.translatedRoot
    Elkies28.K28Z000.datum778.exponent Elkies28.K28Z000.datum779.exponent Elkies28.K28Z000.datum780.exponent
    Elkies28.K28Z000.datum778.root Elkies28.K28Z000.datum779.root Elkies28.K28Z000.datum780.root
    48195 48196 48197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum778 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum778 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum778 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum779 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum779 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum779 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum780 ∈ Elkies28.K28C240.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum780 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum780 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141699) =
      [(48195, 2), (48196, 2), (48197, 2)])

/-- Fully split scalar CSR row 141700, above 588463. -/
theorem row_141700 : ordinaryPi (FullData.A.row (141700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 588463) := ⟨Elkies28.K28Z000.datum785.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141700 : Fin 149155) 588463
    Elkies28.K28Z000.datum785.translatedRoot Elkies28.K28Z000.datum786.translatedRoot Elkies28.K28Z000.datum787.translatedRoot
    Elkies28.K28Z000.datum785.exponent Elkies28.K28Z000.datum786.exponent Elkies28.K28Z000.datum787.exponent
    Elkies28.K28Z000.datum785.root Elkies28.K28Z000.datum786.root Elkies28.K28Z000.datum787.root
    48202 48203 48204
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum785 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum785 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum785 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum786 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum786 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum786 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum787 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum787 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum787 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48204, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141700) =
      [(48202, 2), (48203, 2), (48204, 2)])

/-- Fully split scalar CSR row 141701, above 588493. -/
theorem row_141701 : ordinaryPi (FullData.A.row (141701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 588493) := ⟨Elkies28.K28Z000.datum788.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141701 : Fin 149155) 588493
    Elkies28.K28Z000.datum788.translatedRoot Elkies28.K28Z000.datum789.translatedRoot Elkies28.K28Z000.datum790.translatedRoot
    Elkies28.K28Z000.datum788.exponent Elkies28.K28Z000.datum789.exponent Elkies28.K28Z000.datum790.exponent
    Elkies28.K28Z000.datum788.root Elkies28.K28Z000.datum789.root Elkies28.K28Z000.datum790.root
    48205 48206 48207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum788 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum788 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum788 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum789 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum789 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum789 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum790 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum790 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum790 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141701) =
      [(48205, 2), (48206, 2), (48207, 2)])

/-- Fully split scalar CSR row 141702, above 588503. -/
theorem row_141702 : ordinaryPi (FullData.A.row (141702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 588503) := ⟨Elkies28.K28Z000.datum791.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141702 : Fin 149155) 588503
    Elkies28.K28Z000.datum791.translatedRoot Elkies28.K28Z000.datum792.translatedRoot Elkies28.K28Z000.datum793.translatedRoot
    Elkies28.K28Z000.datum791.exponent Elkies28.K28Z000.datum792.exponent Elkies28.K28Z000.datum793.exponent
    Elkies28.K28Z000.datum791.root Elkies28.K28Z000.datum792.root Elkies28.K28Z000.datum793.root
    48208 48209 48210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum791 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum791 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum791 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum792 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum792 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum792 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum793 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum793 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum793 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141702) =
      [(48208, 2), (48209, 2), (48210, 2)])

/-- Fully split scalar CSR row 141703, above 588521. -/
theorem row_141703 : ordinaryPi (FullData.A.row (141703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 588521) := ⟨Elkies28.K28Z000.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141703 : Fin 149155) 588521
    Elkies28.K28Z000.datum796.translatedRoot Elkies28.K28Z000.datum797.translatedRoot Elkies28.K28Z000.datum798.translatedRoot
    Elkies28.K28Z000.datum796.exponent Elkies28.K28Z000.datum797.exponent Elkies28.K28Z000.datum798.exponent
    Elkies28.K28Z000.datum796.root Elkies28.K28Z000.datum797.root Elkies28.K28Z000.datum798.root
    48213 48214 48215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum796 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum796 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum796 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum797 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum797 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum797 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum798 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum798 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum798 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141703) =
      [(48213, 2), (48214, 2), (48215, 2)])

/-- Fully split scalar CSR row 141704, above 588631. -/
theorem row_141704 : ordinaryPi (FullData.A.row (141704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 588631) := ⟨Elkies28.K28Z000.datum802.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141704 : Fin 149155) 588631
    Elkies28.K28Z000.datum802.translatedRoot Elkies28.K28Z000.datum803.translatedRoot Elkies28.K28Z000.datum804.translatedRoot
    Elkies28.K28Z000.datum802.exponent Elkies28.K28Z000.datum803.exponent Elkies28.K28Z000.datum804.exponent
    Elkies28.K28Z000.datum802.root Elkies28.K28Z000.datum803.root Elkies28.K28Z000.datum804.root
    48219 48220 48221
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum802 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum802 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum802 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum803 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum803 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum803 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum804 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum804 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum804 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48221, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141704) =
      [(48219, 2), (48220, 2), (48221, 2)])

/-- Fully split scalar CSR row 141705, above 588773. -/
theorem row_141705 : ordinaryPi (FullData.A.row (141705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 588773) := ⟨Elkies28.K28Z000.datum810.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141705 : Fin 149155) 588773
    Elkies28.K28Z000.datum810.translatedRoot Elkies28.K28Z000.datum811.translatedRoot Elkies28.K28Z000.datum812.translatedRoot
    Elkies28.K28Z000.datum810.exponent Elkies28.K28Z000.datum811.exponent Elkies28.K28Z000.datum812.exponent
    Elkies28.K28Z000.datum810.root Elkies28.K28Z000.datum811.root Elkies28.K28Z000.datum812.root
    48227 48228 48229
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum810 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum810 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum810 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum811 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum811 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum811 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum812 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum812 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum812 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48229, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141705) =
      [(48227, 2), (48228, 2), (48229, 2)])

/-- Fully split scalar CSR row 141706, above 588877. -/
theorem row_141706 : ordinaryPi (FullData.A.row (141706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 588877) := ⟨Elkies28.K28Z000.datum818.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141706 : Fin 149155) 588877
    Elkies28.K28Z000.datum818.translatedRoot Elkies28.K28Z000.datum819.translatedRoot Elkies28.K28Z000.datum820.translatedRoot
    Elkies28.K28Z000.datum818.exponent Elkies28.K28Z000.datum819.exponent Elkies28.K28Z000.datum820.exponent
    Elkies28.K28Z000.datum818.root Elkies28.K28Z000.datum819.root Elkies28.K28Z000.datum820.root
    48235 48236 48237
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum818 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum818 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum818 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum818 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum818 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum819 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum819 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum819 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum820 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum820 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum820 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48237, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141706) =
      [(48235, 2), (48236, 2), (48237, 2)])

/-- Fully split scalar CSR row 141707, above 588911. -/
theorem row_141707 : ordinaryPi (FullData.A.row (141707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 588911) := ⟨Elkies28.K28Z000.datum822.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141707 : Fin 149155) 588911
    Elkies28.K28Z000.datum822.translatedRoot Elkies28.K28Z000.datum823.translatedRoot Elkies28.K28Z000.datum824.translatedRoot
    Elkies28.K28Z000.datum822.exponent Elkies28.K28Z000.datum823.exponent Elkies28.K28Z000.datum824.exponent
    Elkies28.K28Z000.datum822.root Elkies28.K28Z000.datum823.root Elkies28.K28Z000.datum824.root
    48239 48240 48241
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum822 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum822 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum822 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum823 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum823 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum823 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum824 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum824 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum824 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48241, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141707) =
      [(48239, 2), (48240, 2), (48241, 2)])

/-- Fully split scalar CSR row 141708, above 588941. -/
theorem row_141708 : ordinaryPi (FullData.A.row (141708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 588941) := ⟨Elkies28.K28Z000.datum826.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141708 : Fin 149155) 588941
    Elkies28.K28Z000.datum826.translatedRoot Elkies28.K28Z000.datum827.translatedRoot Elkies28.K28Z000.datum828.translatedRoot
    Elkies28.K28Z000.datum826.exponent Elkies28.K28Z000.datum827.exponent Elkies28.K28Z000.datum828.exponent
    Elkies28.K28Z000.datum826.root Elkies28.K28Z000.datum827.root Elkies28.K28Z000.datum828.root
    48243 48244 48245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum826 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum826 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum826 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum827 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum827 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum827 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum828 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum828 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum828 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141708) =
      [(48243, 2), (48244, 2), (48245, 2)])

/-- Fully split scalar CSR row 141709, above 589027. -/
theorem row_141709 : ordinaryPi (FullData.A.row (141709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 589027) := ⟨Elkies28.K28Z000.datum832.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141709 : Fin 149155) 589027
    Elkies28.K28Z000.datum832.translatedRoot Elkies28.K28Z000.datum833.translatedRoot Elkies28.K28Z000.datum834.translatedRoot
    Elkies28.K28Z000.datum832.exponent Elkies28.K28Z000.datum833.exponent Elkies28.K28Z000.datum834.exponent
    Elkies28.K28Z000.datum832.root Elkies28.K28Z000.datum833.root Elkies28.K28Z000.datum834.root
    48249 48250 48251
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum832 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum832 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum832 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum833 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum833 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum833 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum834 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum834 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum834 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48251, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141709) =
      [(48249, 2), (48250, 2), (48251, 2)])

/-- Fully split scalar CSR row 141710, above 589111. -/
theorem row_141710 : ordinaryPi (FullData.A.row (141710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 589111) := ⟨Elkies28.K28Z000.datum837.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141710 : Fin 149155) 589111
    Elkies28.K28Z000.datum837.translatedRoot Elkies28.K28Z000.datum838.translatedRoot Elkies28.K28Z000.datum839.translatedRoot
    Elkies28.K28Z000.datum837.exponent Elkies28.K28Z000.datum838.exponent Elkies28.K28Z000.datum839.exponent
    Elkies28.K28Z000.datum837.root Elkies28.K28Z000.datum838.root Elkies28.K28Z000.datum839.root
    48254 48255 48256
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum837 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum837 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum837 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum838 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum838 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum838 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum839 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum839 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum839 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48256, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141710) =
      [(48254, 2), (48255, 2), (48256, 2)])

/-- Fully split scalar CSR row 141711, above 589291. -/
theorem row_141711 : ordinaryPi (FullData.A.row (141711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 589291) := ⟨Elkies28.K28Z000.datum849.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141711 : Fin 149155) 589291
    Elkies28.K28Z000.datum849.translatedRoot Elkies28.K28Z000.datum850.translatedRoot Elkies28.K28Z000.datum851.translatedRoot
    Elkies28.K28Z000.datum849.exponent Elkies28.K28Z000.datum850.exponent Elkies28.K28Z000.datum851.exponent
    Elkies28.K28Z000.datum849.root Elkies28.K28Z000.datum850.root Elkies28.K28Z000.datum851.root
    48266 48267 48268
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum849 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum849 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum849 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum850 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum850 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum850 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum851 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum851 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum851 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48268, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141711) =
      [(48266, 2), (48267, 2), (48268, 2)])

/-- Fully split scalar CSR row 141712, above 589471. -/
theorem row_141712 : ordinaryPi (FullData.A.row (141712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 589471) := ⟨Elkies28.K28Z000.datum858.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141712 : Fin 149155) 589471
    Elkies28.K28Z000.datum858.translatedRoot Elkies28.K28Z000.datum859.translatedRoot Elkies28.K28Z000.datum860.translatedRoot
    Elkies28.K28Z000.datum858.exponent Elkies28.K28Z000.datum859.exponent Elkies28.K28Z000.datum860.exponent
    Elkies28.K28Z000.datum858.root Elkies28.K28Z000.datum859.root Elkies28.K28Z000.datum860.root
    48275 48276 48277
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum858 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum858 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum858 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum859 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum859 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum859 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum860 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum860 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum860 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48277, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141712) =
      [(48275, 2), (48276, 2), (48277, 2)])

/-- Fully split scalar CSR row 141713, above 589681. -/
theorem row_141713 : ordinaryPi (FullData.A.row (141713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 589681) := ⟨Elkies28.K28Z000.datum870.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141713 : Fin 149155) 589681
    Elkies28.K28Z000.datum870.translatedRoot Elkies28.K28Z000.datum871.translatedRoot Elkies28.K28Z000.datum872.translatedRoot
    Elkies28.K28Z000.datum870.exponent Elkies28.K28Z000.datum871.exponent Elkies28.K28Z000.datum872.exponent
    Elkies28.K28Z000.datum870.root Elkies28.K28Z000.datum871.root Elkies28.K28Z000.datum872.root
    48287 48288 48289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum870 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum870 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum870 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum871 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum871 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum871 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum872 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum872 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum872 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141713) =
      [(48287, 2), (48288, 2), (48289, 2)])

/-- Fully split scalar CSR row 141714, above 589783. -/
theorem row_141714 : ordinaryPi (FullData.A.row (141714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 589783) := ⟨Elkies28.K28Z000.datum876.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141714 : Fin 149155) 589783
    Elkies28.K28Z000.datum876.translatedRoot Elkies28.K28Z000.datum877.translatedRoot Elkies28.K28Z000.datum878.translatedRoot
    Elkies28.K28Z000.datum876.exponent Elkies28.K28Z000.datum877.exponent Elkies28.K28Z000.datum878.exponent
    Elkies28.K28Z000.datum876.root Elkies28.K28Z000.datum877.root Elkies28.K28Z000.datum878.root
    48293 48294 48295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum876 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum876 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum876 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum877 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum877 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum877 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum878 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum878 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum878 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141714) =
      [(48293, 2), (48294, 2), (48295, 2)])

/-- Fully split scalar CSR row 141715, above 589807. -/
theorem row_141715 : ordinaryPi (FullData.A.row (141715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 589807) := ⟨Elkies28.K28Z000.datum880.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141715 : Fin 149155) 589807
    Elkies28.K28Z000.datum880.translatedRoot Elkies28.K28Z000.datum881.translatedRoot Elkies28.K28Z000.datum882.translatedRoot
    Elkies28.K28Z000.datum880.exponent Elkies28.K28Z000.datum881.exponent Elkies28.K28Z000.datum882.exponent
    Elkies28.K28Z000.datum880.root Elkies28.K28Z000.datum881.root Elkies28.K28Z000.datum882.root
    48297 48298 48299
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum880 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum880 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum880 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum881 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum881 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum881 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum882 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum882 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum882 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48299, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141715) =
      [(48297, 2), (48298, 2), (48299, 2)])

/-- Fully split scalar CSR row 141716, above 589847. -/
theorem row_141716 : ordinaryPi (FullData.A.row (141716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 589847) := ⟨Elkies28.K28Z000.datum885.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141716 : Fin 149155) 589847
    Elkies28.K28Z000.datum885.translatedRoot Elkies28.K28Z000.datum886.translatedRoot Elkies28.K28Z000.datum887.translatedRoot
    Elkies28.K28Z000.datum885.exponent Elkies28.K28Z000.datum886.exponent Elkies28.K28Z000.datum887.exponent
    Elkies28.K28Z000.datum885.root Elkies28.K28Z000.datum886.root Elkies28.K28Z000.datum887.root
    48302 48303 48304
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum885 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum885 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum885 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum886 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum886 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum886 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum887 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum887 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum887 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48304, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141716) =
      [(48302, 2), (48303, 2), (48304, 2)])

/-- Fully split scalar CSR row 141717, above 589861. -/
theorem row_141717 : ordinaryPi (FullData.A.row (141717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 589861) := ⟨Elkies28.K28Z000.datum889.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141717 : Fin 149155) 589861
    Elkies28.K28Z000.datum889.translatedRoot Elkies28.K28Z000.datum890.translatedRoot Elkies28.K28Z000.datum891.translatedRoot
    Elkies28.K28Z000.datum889.exponent Elkies28.K28Z000.datum890.exponent Elkies28.K28Z000.datum891.exponent
    Elkies28.K28Z000.datum889.root Elkies28.K28Z000.datum890.root Elkies28.K28Z000.datum891.root
    48306 48307 48308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum889 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum889 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum889 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum890 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum890 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum890 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum891 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum891 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum891 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141717) =
      [(48306, 2), (48307, 2), (48308, 2)])

/-- Fully split scalar CSR row 141718, above 589903. -/
theorem row_141718 : ordinaryPi (FullData.A.row (141718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 589903) := ⟨Elkies28.K28Z000.datum893.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141718 : Fin 149155) 589903
    Elkies28.K28Z000.datum893.translatedRoot Elkies28.K28Z000.datum894.translatedRoot Elkies28.K28Z000.datum895.translatedRoot
    Elkies28.K28Z000.datum893.exponent Elkies28.K28Z000.datum894.exponent Elkies28.K28Z000.datum895.exponent
    Elkies28.K28Z000.datum893.root Elkies28.K28Z000.datum894.root Elkies28.K28Z000.datum895.root
    48310 48311 48312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum893 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum893 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum893 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum894 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum894 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum894 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum895 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum895 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum895 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141718) =
      [(48310, 2), (48311, 2), (48312, 2)])

/-- Fully split scalar CSR row 141719, above 590033. -/
theorem row_141719 : ordinaryPi (FullData.A.row (141719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 590033) := ⟨Elkies28.K28Z000.datum899.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141719 : Fin 149155) 590033
    Elkies28.K28Z000.datum899.translatedRoot Elkies28.K28Z000.datum900.translatedRoot Elkies28.K28Z000.datum901.translatedRoot
    Elkies28.K28Z000.datum899.exponent Elkies28.K28Z000.datum900.exponent Elkies28.K28Z000.datum901.exponent
    Elkies28.K28Z000.datum899.root Elkies28.K28Z000.datum900.root Elkies28.K28Z000.datum901.root
    48316 48317 48318
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum899 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum899 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum899 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum900 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum900 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum900 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum901 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum901 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum901 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48318, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141719) =
      [(48316, 2), (48317, 2), (48318, 2)])

/-- Fully split scalar CSR row 141720, above 590041. -/
theorem row_141720 : ordinaryPi (FullData.A.row (141720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 590041) := ⟨Elkies28.K28Z000.datum902.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141720 : Fin 149155) 590041
    Elkies28.K28Z000.datum902.translatedRoot Elkies28.K28Z000.datum903.translatedRoot Elkies28.K28Z000.datum904.translatedRoot
    Elkies28.K28Z000.datum902.exponent Elkies28.K28Z000.datum903.exponent Elkies28.K28Z000.datum904.exponent
    Elkies28.K28Z000.datum902.root Elkies28.K28Z000.datum903.root Elkies28.K28Z000.datum904.root
    48319 48320 48321
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum902 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum902 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum902 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum903 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum903 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum903 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum904 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum904 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum904 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48321, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141720) =
      [(48319, 2), (48320, 2), (48321, 2)])

/-- Fully split scalar CSR row 141721, above 590137. -/
theorem row_141721 : ordinaryPi (FullData.A.row (141721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 590137) := ⟨Elkies28.K28Z000.datum911.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141721 : Fin 149155) 590137
    Elkies28.K28Z000.datum911.translatedRoot Elkies28.K28Z000.datum912.translatedRoot Elkies28.K28Z000.datum913.translatedRoot
    Elkies28.K28Z000.datum911.exponent Elkies28.K28Z000.datum912.exponent Elkies28.K28Z000.datum913.exponent
    Elkies28.K28Z000.datum911.root Elkies28.K28Z000.datum912.root Elkies28.K28Z000.datum913.root
    48328 48329 48330
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum911 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum911 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum911 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum912 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum912 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum912 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum913 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum913 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum913 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48330, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141721) =
      [(48328, 2), (48329, 2), (48330, 2)])

/-- Fully split scalar CSR row 141722, above 590201. -/
theorem row_141722 : ordinaryPi (FullData.A.row (141722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 590201) := ⟨Elkies28.K28Z000.datum917.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141722 : Fin 149155) 590201
    Elkies28.K28Z000.datum917.translatedRoot Elkies28.K28Z000.datum918.translatedRoot Elkies28.K28Z000.datum919.translatedRoot
    Elkies28.K28Z000.datum917.exponent Elkies28.K28Z000.datum918.exponent Elkies28.K28Z000.datum919.exponent
    Elkies28.K28Z000.datum917.root Elkies28.K28Z000.datum918.root Elkies28.K28Z000.datum919.root
    48334 48335 48336
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum917 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum917 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum917 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum918 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum918 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum918 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum919 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum919 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum919 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48336, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141722) =
      [(48334, 2), (48335, 2), (48336, 2)])

/-- Fully split scalar CSR row 141723, above 590207. -/
theorem row_141723 : ordinaryPi (FullData.A.row (141723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 590207) := ⟨Elkies28.K28Z000.datum920.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141723 : Fin 149155) 590207
    Elkies28.K28Z000.datum920.translatedRoot Elkies28.K28Z000.datum921.translatedRoot Elkies28.K28Z000.datum922.translatedRoot
    Elkies28.K28Z000.datum920.exponent Elkies28.K28Z000.datum921.exponent Elkies28.K28Z000.datum922.exponent
    Elkies28.K28Z000.datum920.root Elkies28.K28Z000.datum921.root Elkies28.K28Z000.datum922.root
    48337 48338 48339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum920 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum920 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum920 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum921 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum921 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum921 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum922 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum922 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum922 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141723) =
      [(48337, 2), (48338, 2), (48339, 2)])

/-- Fully split scalar CSR row 141724, above 590269. -/
theorem row_141724 : ordinaryPi (FullData.A.row (141724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 590269) := ⟨Elkies28.K28Z000.datum925.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141724 : Fin 149155) 590269
    Elkies28.K28Z000.datum925.translatedRoot Elkies28.K28Z000.datum926.translatedRoot Elkies28.K28Z000.datum927.translatedRoot
    Elkies28.K28Z000.datum925.exponent Elkies28.K28Z000.datum926.exponent Elkies28.K28Z000.datum927.exponent
    Elkies28.K28Z000.datum925.root Elkies28.K28Z000.datum926.root Elkies28.K28Z000.datum927.root
    48342 48343 48344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum925 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum925 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum925 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum926 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum926 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum926 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum927 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum927 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum927 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141724) =
      [(48342, 2), (48343, 2), (48344, 2)])

/-- Fully split scalar CSR row 141725, above 590309. -/
theorem row_141725 : ordinaryPi (FullData.A.row (141725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 590309) := ⟨Elkies28.K28Z000.datum929.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141725 : Fin 149155) 590309
    Elkies28.K28Z000.datum929.translatedRoot Elkies28.K28Z000.datum930.translatedRoot Elkies28.K28Z000.datum931.translatedRoot
    Elkies28.K28Z000.datum929.exponent Elkies28.K28Z000.datum930.exponent Elkies28.K28Z000.datum931.exponent
    Elkies28.K28Z000.datum929.root Elkies28.K28Z000.datum930.root Elkies28.K28Z000.datum931.root
    48346 48347 48348
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum929 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum929 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum929 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum930 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum930 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum930 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum931 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum931 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum931 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48348, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141725) =
      [(48346, 2), (48347, 2), (48348, 2)])

/-- Fully split scalar CSR row 141726, above 590399. -/
theorem row_141726 : ordinaryPi (FullData.A.row (141726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 590399) := ⟨Elkies28.K28Z000.datum936.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141726 : Fin 149155) 590399
    Elkies28.K28Z000.datum936.translatedRoot Elkies28.K28Z000.datum937.translatedRoot Elkies28.K28Z000.datum938.translatedRoot
    Elkies28.K28Z000.datum936.exponent Elkies28.K28Z000.datum937.exponent Elkies28.K28Z000.datum938.exponent
    Elkies28.K28Z000.datum936.root Elkies28.K28Z000.datum937.root Elkies28.K28Z000.datum938.root
    48353 48354 48355
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum936 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum936 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum936 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum937 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum937 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum937 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum938 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum938 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum938 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48355, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141726) =
      [(48353, 2), (48354, 2), (48355, 2)])

/-- Fully split scalar CSR row 141727, above 590573. -/
theorem row_141727 : ordinaryPi (FullData.A.row (141727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 590573) := ⟨Elkies28.K28Z000.datum941.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141727 : Fin 149155) 590573
    Elkies28.K28Z000.datum941.translatedRoot Elkies28.K28Z000.datum942.translatedRoot Elkies28.K28Z000.datum943.translatedRoot
    Elkies28.K28Z000.datum941.exponent Elkies28.K28Z000.datum942.exponent Elkies28.K28Z000.datum943.exponent
    Elkies28.K28Z000.datum941.root Elkies28.K28Z000.datum942.root Elkies28.K28Z000.datum943.root
    48358 48359 48360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum941 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum941 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum941 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum942 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum942 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum942 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum943 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum943 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum943 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141727) =
      [(48358, 2), (48359, 2), (48360, 2)])

/-- Fully split scalar CSR row 141728, above 590627. -/
theorem row_141728 : ordinaryPi (FullData.A.row (141728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 590627) := ⟨Elkies28.K28Z000.datum947.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141728 : Fin 149155) 590627
    Elkies28.K28Z000.datum947.translatedRoot Elkies28.K28Z000.datum948.translatedRoot Elkies28.K28Z000.datum949.translatedRoot
    Elkies28.K28Z000.datum947.exponent Elkies28.K28Z000.datum948.exponent Elkies28.K28Z000.datum949.exponent
    Elkies28.K28Z000.datum947.root Elkies28.K28Z000.datum948.root Elkies28.K28Z000.datum949.root
    48364 48365 48366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum947 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum947 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum947 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum948 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum948 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum948 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum949 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum949 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum949 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141728) =
      [(48364, 2), (48365, 2), (48366, 2)])

/-- Fully split scalar CSR row 141729, above 590641. -/
theorem row_141729 : ordinaryPi (FullData.A.row (141729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 590641) := ⟨Elkies28.K28Z000.datum950.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141729 : Fin 149155) 590641
    Elkies28.K28Z000.datum950.translatedRoot Elkies28.K28Z000.datum951.translatedRoot Elkies28.K28Z000.datum952.translatedRoot
    Elkies28.K28Z000.datum950.exponent Elkies28.K28Z000.datum951.exponent Elkies28.K28Z000.datum952.exponent
    Elkies28.K28Z000.datum950.root Elkies28.K28Z000.datum951.root Elkies28.K28Z000.datum952.root
    48367 48368 48369
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum950 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum950 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum950 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum950 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum950 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum951 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum951 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum951 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum952 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum952 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum952 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48369, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141729) =
      [(48367, 2), (48368, 2), (48369, 2)])

/-- Fully split scalar CSR row 141730, above 590669. -/
theorem row_141730 : ordinaryPi (FullData.A.row (141730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 590669) := ⟨Elkies28.K28Z000.datum955.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141730 : Fin 149155) 590669
    Elkies28.K28Z000.datum955.translatedRoot Elkies28.K28Z000.datum956.translatedRoot Elkies28.K28Z000.datum957.translatedRoot
    Elkies28.K28Z000.datum955.exponent Elkies28.K28Z000.datum956.exponent Elkies28.K28Z000.datum957.exponent
    Elkies28.K28Z000.datum955.root Elkies28.K28Z000.datum956.root Elkies28.K28Z000.datum957.root
    48372 48373 48374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum955 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum955 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum955 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum956 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum956 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum956 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum957 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum957 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum957 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141730) =
      [(48372, 2), (48373, 2), (48374, 2)])

/-- Fully split scalar CSR row 141731, above 590809. -/
theorem row_141731 : ordinaryPi (FullData.A.row (141731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 590809) := ⟨Elkies28.K28Z000.datum961.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141731 : Fin 149155) 590809
    Elkies28.K28Z000.datum961.translatedRoot Elkies28.K28Z000.datum962.translatedRoot Elkies28.K28Z000.datum963.translatedRoot
    Elkies28.K28Z000.datum961.exponent Elkies28.K28Z000.datum962.exponent Elkies28.K28Z000.datum963.exponent
    Elkies28.K28Z000.datum961.root Elkies28.K28Z000.datum962.root Elkies28.K28Z000.datum963.root
    48378 48379 48380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum961 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum961 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum961 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum962 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum962 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum962 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum963 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum963 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum963 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141731) =
      [(48378, 2), (48379, 2), (48380, 2)])

/-- Fully split scalar CSR row 141732, above 590923. -/
theorem row_141732 : ordinaryPi (FullData.A.row (141732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 590923) := ⟨Elkies28.K28Z000.datum969.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141732 : Fin 149155) 590923
    Elkies28.K28Z000.datum969.translatedRoot Elkies28.K28Z000.datum970.translatedRoot Elkies28.K28Z000.datum971.translatedRoot
    Elkies28.K28Z000.datum969.exponent Elkies28.K28Z000.datum970.exponent Elkies28.K28Z000.datum971.exponent
    Elkies28.K28Z000.datum969.root Elkies28.K28Z000.datum970.root Elkies28.K28Z000.datum971.root
    48386 48387 48388
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum969 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum969 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum969 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum970 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum970 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum970 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum971 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum971 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum971 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48388, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141732) =
      [(48386, 2), (48387, 2), (48388, 2)])

/-- Fully split scalar CSR row 141733, above 590959. -/
theorem row_141733 : ordinaryPi (FullData.A.row (141733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 590959) := ⟨Elkies28.K28Z000.datum973.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141733 : Fin 149155) 590959
    Elkies28.K28Z000.datum973.translatedRoot Elkies28.K28Z000.datum974.translatedRoot Elkies28.K28Z000.datum975.translatedRoot
    Elkies28.K28Z000.datum973.exponent Elkies28.K28Z000.datum974.exponent Elkies28.K28Z000.datum975.exponent
    Elkies28.K28Z000.datum973.root Elkies28.K28Z000.datum974.root Elkies28.K28Z000.datum975.root
    48390 48391 48392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum973 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum973 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum973 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum974 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum974 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum974 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum975 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum975 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum975 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141733) =
      [(48390, 2), (48391, 2), (48392, 2)])

/-- Fully split scalar CSR row 141734, above 591023. -/
theorem row_141734 : ordinaryPi (FullData.A.row (141734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 591023) := ⟨Elkies28.K28Z000.datum979.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141734 : Fin 149155) 591023
    Elkies28.K28Z000.datum979.translatedRoot Elkies28.K28Z000.datum980.translatedRoot Elkies28.K28Z000.datum981.translatedRoot
    Elkies28.K28Z000.datum979.exponent Elkies28.K28Z000.datum980.exponent Elkies28.K28Z000.datum981.exponent
    Elkies28.K28Z000.datum979.root Elkies28.K28Z000.datum980.root Elkies28.K28Z000.datum981.root
    48396 48397 48398
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum979 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum979 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum979 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum980 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum980 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum980 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum981 ∈ Elkies28.K28C241.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum981 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum981 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48398, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141734) =
      [(48396, 2), (48397, 2), (48398, 2)])

/-- Fully split scalar CSR row 141735, above 591113. -/
theorem row_141735 : ordinaryPi (FullData.A.row (141735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 591113) := ⟨Elkies28.K28Z000.datum985.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141735 : Fin 149155) 591113
    Elkies28.K28Z000.datum985.translatedRoot Elkies28.K28Z000.datum986.translatedRoot Elkies28.K28Z000.datum987.translatedRoot
    Elkies28.K28Z000.datum985.exponent Elkies28.K28Z000.datum986.exponent Elkies28.K28Z000.datum987.exponent
    Elkies28.K28Z000.datum985.root Elkies28.K28Z000.datum986.root Elkies28.K28Z000.datum987.root
    48402 48403 48404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum985 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum985 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum985 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum986 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum986 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum986 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum987 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum987 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum987 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141735) =
      [(48402, 2), (48403, 2), (48404, 2)])

/-- Fully split scalar CSR row 141736, above 591163. -/
theorem row_141736 : ordinaryPi (FullData.A.row (141736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 591163) := ⟨Elkies28.K28Z000.datum991.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141736 : Fin 149155) 591163
    Elkies28.K28Z000.datum991.translatedRoot Elkies28.K28Z000.datum992.translatedRoot Elkies28.K28Z000.datum993.translatedRoot
    Elkies28.K28Z000.datum991.exponent Elkies28.K28Z000.datum992.exponent Elkies28.K28Z000.datum993.exponent
    Elkies28.K28Z000.datum991.root Elkies28.K28Z000.datum992.root Elkies28.K28Z000.datum993.root
    48408 48409 48410
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum991 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum991 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum991 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum992 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum992 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum992 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum993 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum993 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum993 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48410, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141736) =
      [(48408, 2), (48409, 2), (48410, 2)])

/-- Fully split scalar CSR row 141737, above 591259. -/
theorem row_141737 : ordinaryPi (FullData.A.row (141737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 591259) := ⟨Elkies28.K28Z000.datum997.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141737 : Fin 149155) 591259
    Elkies28.K28Z000.datum997.translatedRoot Elkies28.K28Z000.datum998.translatedRoot Elkies28.K28Z000.datum999.translatedRoot
    Elkies28.K28Z000.datum997.exponent Elkies28.K28Z000.datum998.exponent Elkies28.K28Z000.datum999.exponent
    Elkies28.K28Z000.datum997.root Elkies28.K28Z000.datum998.root Elkies28.K28Z000.datum999.root
    48414 48415 48416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum997 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum997 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum997 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum998 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum998 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum998 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum999 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum999 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum999 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141737) =
      [(48414, 2), (48415, 2), (48416, 2)])

/-- Fully split scalar CSR row 141738, above 591317. -/
theorem row_141738 : ordinaryPi (FullData.A.row (141738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 591317) := ⟨Elkies28.K28Z001.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141738 : Fin 149155) 591317
    Elkies28.K28Z001.datum002.translatedRoot Elkies28.K28Z001.datum003.translatedRoot Elkies28.K28Z001.datum004.translatedRoot
    Elkies28.K28Z001.datum002.exponent Elkies28.K28Z001.datum003.exponent Elkies28.K28Z001.datum004.exponent
    Elkies28.K28Z001.datum002.root Elkies28.K28Z001.datum003.root Elkies28.K28Z001.datum004.root
    48419 48420 48421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum002 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum002 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum002 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum003 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum003 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum003 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum004 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum004 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum004 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141738) =
      [(48419, 2), (48420, 2), (48421, 2)])

/-- Fully split scalar CSR row 141739, above 591599. -/
theorem row_141739 : ordinaryPi (FullData.A.row (141739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 591599) := ⟨Elkies28.K28Z001.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141739 : Fin 149155) 591599
    Elkies28.K28Z001.datum013.translatedRoot Elkies28.K28Z001.datum014.translatedRoot Elkies28.K28Z001.datum015.translatedRoot
    Elkies28.K28Z001.datum013.exponent Elkies28.K28Z001.datum014.exponent Elkies28.K28Z001.datum015.exponent
    Elkies28.K28Z001.datum013.root Elkies28.K28Z001.datum014.root Elkies28.K28Z001.datum015.root
    48430 48431 48432
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum013 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum013 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum013 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum014 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum014 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum014 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum015 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum015 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum015 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48432, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141739) =
      [(48430, 2), (48431, 2), (48432, 2)])

/-- Fully split scalar CSR row 141740, above 591751. -/
theorem row_141740 : ordinaryPi (FullData.A.row (141740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 591751) := ⟨Elkies28.K28Z001.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141740 : Fin 149155) 591751
    Elkies28.K28Z001.datum022.translatedRoot Elkies28.K28Z001.datum023.translatedRoot Elkies28.K28Z001.datum024.translatedRoot
    Elkies28.K28Z001.datum022.exponent Elkies28.K28Z001.datum023.exponent Elkies28.K28Z001.datum024.exponent
    Elkies28.K28Z001.datum022.root Elkies28.K28Z001.datum023.root Elkies28.K28Z001.datum024.root
    48439 48440 48441
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum022 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum022 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum022 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum023 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum023 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum023 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum024 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum024 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum024 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48441, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141740) =
      [(48439, 2), (48440, 2), (48441, 2)])

/-- Fully split scalar CSR row 141741, above 591959. -/
theorem row_141741 : ordinaryPi (FullData.A.row (141741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 591959) := ⟨Elkies28.K28Z001.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141741 : Fin 149155) 591959
    Elkies28.K28Z001.datum031.translatedRoot Elkies28.K28Z001.datum032.translatedRoot Elkies28.K28Z001.datum033.translatedRoot
    Elkies28.K28Z001.datum031.exponent Elkies28.K28Z001.datum032.exponent Elkies28.K28Z001.datum033.exponent
    Elkies28.K28Z001.datum031.root Elkies28.K28Z001.datum032.root Elkies28.K28Z001.datum033.root
    48448 48449 48450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum031 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum031 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum031 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum032 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum032 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum032 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum033 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum033 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum033 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141741) =
      [(48448, 2), (48449, 2), (48450, 2)])

/-- Fully split scalar CSR row 141742, above 592061. -/
theorem row_141742 : ordinaryPi (FullData.A.row (141742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 592061) := ⟨Elkies28.K28Z001.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141742 : Fin 149155) 592061
    Elkies28.K28Z001.datum037.translatedRoot Elkies28.K28Z001.datum038.translatedRoot Elkies28.K28Z001.datum039.translatedRoot
    Elkies28.K28Z001.datum037.exponent Elkies28.K28Z001.datum038.exponent Elkies28.K28Z001.datum039.exponent
    Elkies28.K28Z001.datum037.root Elkies28.K28Z001.datum038.root Elkies28.K28Z001.datum039.root
    48454 48455 48456
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum037 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum037 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum037 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum038 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum038 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum038 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum039 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum039 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum039 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48456, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141742) =
      [(48454, 2), (48455, 2), (48456, 2)])

/-- Fully split scalar CSR row 141743, above 592129. -/
theorem row_141743 : ordinaryPi (FullData.A.row (141743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 592129) := ⟨Elkies28.K28Z001.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141743 : Fin 149155) 592129
    Elkies28.K28Z001.datum041.translatedRoot Elkies28.K28Z001.datum042.translatedRoot Elkies28.K28Z001.datum043.translatedRoot
    Elkies28.K28Z001.datum041.exponent Elkies28.K28Z001.datum042.exponent Elkies28.K28Z001.datum043.exponent
    Elkies28.K28Z001.datum041.root Elkies28.K28Z001.datum042.root Elkies28.K28Z001.datum043.root
    48458 48459 48460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum041 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum041 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum042 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum042 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum042 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum043 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum043 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum043 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141743) =
      [(48458, 2), (48459, 2), (48460, 2)])

/-- Fully split scalar CSR row 141744, above 592157. -/
theorem row_141744 : ordinaryPi (FullData.A.row (141744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 592157) := ⟨Elkies28.K28Z001.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141744 : Fin 149155) 592157
    Elkies28.K28Z001.datum045.translatedRoot Elkies28.K28Z001.datum046.translatedRoot Elkies28.K28Z001.datum047.translatedRoot
    Elkies28.K28Z001.datum045.exponent Elkies28.K28Z001.datum046.exponent Elkies28.K28Z001.datum047.exponent
    Elkies28.K28Z001.datum045.root Elkies28.K28Z001.datum046.root Elkies28.K28Z001.datum047.root
    48462 48463 48464
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum045 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum045 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum045 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum046 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum046 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum046 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum047 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum047 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum047 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48464, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141744) =
      [(48462, 2), (48463, 2), (48464, 2)])

/-- Fully split scalar CSR row 141745, above 592261. -/
theorem row_141745 : ordinaryPi (FullData.A.row (141745 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 592261) := ⟨Elkies28.K28Z001.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141745 : Fin 149155) 592261
    Elkies28.K28Z001.datum053.translatedRoot Elkies28.K28Z001.datum054.translatedRoot Elkies28.K28Z001.datum055.translatedRoot
    Elkies28.K28Z001.datum053.exponent Elkies28.K28Z001.datum054.exponent Elkies28.K28Z001.datum055.exponent
    Elkies28.K28Z001.datum053.root Elkies28.K28Z001.datum054.root Elkies28.K28Z001.datum055.root
    48470 48471 48472
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum053 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum053 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum053 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum054 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum054 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum054 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum055 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum055 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum055 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48472, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141745) =
      [(48470, 2), (48471, 2), (48472, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
