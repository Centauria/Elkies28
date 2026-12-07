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
/-- Fully split scalar CSR row 143446, above 733561. -/
theorem row_143446 : ordinaryPi (FullData.A.row (143446 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 733561) := ⟨Elkies28.K28Z011.datum429.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143446 : Fin 149155) 733561
    Elkies28.K28Z011.datum429.translatedRoot Elkies28.K28Z011.datum430.translatedRoot Elkies28.K28Z011.datum431.translatedRoot
    Elkies28.K28Z011.datum429.exponent Elkies28.K28Z011.datum430.exponent Elkies28.K28Z011.datum431.exponent
    Elkies28.K28Z011.datum429.root Elkies28.K28Z011.datum430.root Elkies28.K28Z011.datum431.root
    58846 58847 58848
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum429 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum429 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum429 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum430 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum430 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum430 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum431 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum431 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum431 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58848, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143446) =
      [(58846, 2), (58847, 2), (58848, 2)])

/-- Fully split scalar CSR row 143447, above 733619. -/
theorem row_143447 : ordinaryPi (FullData.A.row (143447 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 733619) := ⟨Elkies28.K28Z011.datum433.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143447 : Fin 149155) 733619
    Elkies28.K28Z011.datum433.translatedRoot Elkies28.K28Z011.datum434.translatedRoot Elkies28.K28Z011.datum435.translatedRoot
    Elkies28.K28Z011.datum433.exponent Elkies28.K28Z011.datum434.exponent Elkies28.K28Z011.datum435.exponent
    Elkies28.K28Z011.datum433.root Elkies28.K28Z011.datum434.root Elkies28.K28Z011.datum435.root
    58850 58851 58852
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum433 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum433 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum433 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum434 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum434 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum434 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum435 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum435 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum435 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58852, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143447) =
      [(58850, 2), (58851, 2), (58852, 2)])

/-- Fully split scalar CSR row 143448, above 733651. -/
theorem row_143448 : ordinaryPi (FullData.A.row (143448 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 733651) := ⟨Elkies28.K28Z011.datum437.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143448 : Fin 149155) 733651
    Elkies28.K28Z011.datum437.translatedRoot Elkies28.K28Z011.datum438.translatedRoot Elkies28.K28Z011.datum439.translatedRoot
    Elkies28.K28Z011.datum437.exponent Elkies28.K28Z011.datum438.exponent Elkies28.K28Z011.datum439.exponent
    Elkies28.K28Z011.datum437.root Elkies28.K28Z011.datum438.root Elkies28.K28Z011.datum439.root
    58854 58855 58856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum437 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum437 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum437 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum438 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum438 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum438 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum439 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum439 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum439 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143448) =
      [(58854, 2), (58855, 2), (58856, 2)])

/-- Fully split scalar CSR row 143449, above 733823. -/
theorem row_143449 : ordinaryPi (FullData.A.row (143449 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 733823) := ⟨Elkies28.K28Z011.datum449.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143449 : Fin 149155) 733823
    Elkies28.K28Z011.datum449.translatedRoot Elkies28.K28Z011.datum450.translatedRoot Elkies28.K28Z011.datum451.translatedRoot
    Elkies28.K28Z011.datum449.exponent Elkies28.K28Z011.datum450.exponent Elkies28.K28Z011.datum451.exponent
    Elkies28.K28Z011.datum449.root Elkies28.K28Z011.datum450.root Elkies28.K28Z011.datum451.root
    58866 58867 58868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum449 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum449 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum449 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum450 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum450 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum450 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum451 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum451 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum451 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143449) =
      [(58866, 2), (58867, 2), (58868, 2)])

/-- Fully split scalar CSR row 143450, above 733841. -/
theorem row_143450 : ordinaryPi (FullData.A.row (143450 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 733841) := ⟨Elkies28.K28Z011.datum452.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143450 : Fin 149155) 733841
    Elkies28.K28Z011.datum452.translatedRoot Elkies28.K28Z011.datum453.translatedRoot Elkies28.K28Z011.datum454.translatedRoot
    Elkies28.K28Z011.datum452.exponent Elkies28.K28Z011.datum453.exponent Elkies28.K28Z011.datum454.exponent
    Elkies28.K28Z011.datum452.root Elkies28.K28Z011.datum453.root Elkies28.K28Z011.datum454.root
    58869 58870 58871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum452 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum452 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum452 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum453 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum453 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum453 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum454 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum454 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum454 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143450) =
      [(58869, 2), (58870, 2), (58871, 2)])

/-- Fully split scalar CSR row 143451, above 734003. -/
theorem row_143451 : ordinaryPi (FullData.A.row (143451 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 734003) := ⟨Elkies28.K28Z011.datum462.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143451 : Fin 149155) 734003
    Elkies28.K28Z011.datum462.translatedRoot Elkies28.K28Z011.datum463.translatedRoot Elkies28.K28Z011.datum464.translatedRoot
    Elkies28.K28Z011.datum462.exponent Elkies28.K28Z011.datum463.exponent Elkies28.K28Z011.datum464.exponent
    Elkies28.K28Z011.datum462.root Elkies28.K28Z011.datum463.root Elkies28.K28Z011.datum464.root
    58879 58880 58881
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum462 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum462 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum462 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum463 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum463 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum463 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum464 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum464 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum464 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58881, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143451) =
      [(58879, 2), (58880, 2), (58881, 2)])

/-- Fully split scalar CSR row 143452, above 734057. -/
theorem row_143452 : ordinaryPi (FullData.A.row (143452 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 734057) := ⟨Elkies28.K28Z011.datum468.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143452 : Fin 149155) 734057
    Elkies28.K28Z011.datum468.translatedRoot Elkies28.K28Z011.datum469.translatedRoot Elkies28.K28Z011.datum470.translatedRoot
    Elkies28.K28Z011.datum468.exponent Elkies28.K28Z011.datum469.exponent Elkies28.K28Z011.datum470.exponent
    Elkies28.K28Z011.datum468.root Elkies28.K28Z011.datum469.root Elkies28.K28Z011.datum470.root
    58885 58886 58887
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum468 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum468 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum468 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum469 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum469 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum469 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum470 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum470 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum470 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58887, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143452) =
      [(58885, 2), (58886, 2), (58887, 2)])

/-- Fully split scalar CSR row 143453, above 734177. -/
theorem row_143453 : ordinaryPi (FullData.A.row (143453 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 734177) := ⟨Elkies28.K28Z011.datum475.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143453 : Fin 149155) 734177
    Elkies28.K28Z011.datum475.translatedRoot Elkies28.K28Z011.datum476.translatedRoot Elkies28.K28Z011.datum477.translatedRoot
    Elkies28.K28Z011.datum475.exponent Elkies28.K28Z011.datum476.exponent Elkies28.K28Z011.datum477.exponent
    Elkies28.K28Z011.datum475.root Elkies28.K28Z011.datum476.root Elkies28.K28Z011.datum477.root
    58892 58893 58894
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum475 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum475 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum475 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum476 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum476 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum476 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum477 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum477 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum477 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58894, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143453) =
      [(58892, 2), (58893, 2), (58894, 2)])

/-- Fully split scalar CSR row 143454, above 734221. -/
theorem row_143454 : ordinaryPi (FullData.A.row (143454 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 734221) := ⟨Elkies28.K28Z011.datum481.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143454 : Fin 149155) 734221
    Elkies28.K28Z011.datum481.translatedRoot Elkies28.K28Z011.datum482.translatedRoot Elkies28.K28Z011.datum483.translatedRoot
    Elkies28.K28Z011.datum481.exponent Elkies28.K28Z011.datum482.exponent Elkies28.K28Z011.datum483.exponent
    Elkies28.K28Z011.datum481.root Elkies28.K28Z011.datum482.root Elkies28.K28Z011.datum483.root
    58898 58899 58900
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum481 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum481 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum481 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum482 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum482 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum482 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum483 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum483 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum483 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58900, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143454) =
      [(58898, 2), (58899, 2), (58900, 2)])

/-- Fully split scalar CSR row 143455, above 734273. -/
theorem row_143455 : ordinaryPi (FullData.A.row (143455 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 734273) := ⟨Elkies28.K28Z011.datum485.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143455 : Fin 149155) 734273
    Elkies28.K28Z011.datum485.translatedRoot Elkies28.K28Z011.datum486.translatedRoot Elkies28.K28Z011.datum487.translatedRoot
    Elkies28.K28Z011.datum485.exponent Elkies28.K28Z011.datum486.exponent Elkies28.K28Z011.datum487.exponent
    Elkies28.K28Z011.datum485.root Elkies28.K28Z011.datum486.root Elkies28.K28Z011.datum487.root
    58902 58903 58904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum485 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum485 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum485 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum486 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum486 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum486 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum487 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum487 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum487 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143455) =
      [(58902, 2), (58903, 2), (58904, 2)])

/-- Fully split scalar CSR row 143456, above 734291. -/
theorem row_143456 : ordinaryPi (FullData.A.row (143456 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 734291) := ⟨Elkies28.K28Z011.datum488.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143456 : Fin 149155) 734291
    Elkies28.K28Z011.datum488.translatedRoot Elkies28.K28Z011.datum489.translatedRoot Elkies28.K28Z011.datum490.translatedRoot
    Elkies28.K28Z011.datum488.exponent Elkies28.K28Z011.datum489.exponent Elkies28.K28Z011.datum490.exponent
    Elkies28.K28Z011.datum488.root Elkies28.K28Z011.datum489.root Elkies28.K28Z011.datum490.root
    58905 58906 58907
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum488 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum488 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum488 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum489 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum489 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum489 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum490 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum490 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum490 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58907, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143456) =
      [(58905, 2), (58906, 2), (58907, 2)])

/-- Fully split scalar CSR row 143457, above 734303. -/
theorem row_143457 : ordinaryPi (FullData.A.row (143457 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 734303) := ⟨Elkies28.K28Z011.datum491.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143457 : Fin 149155) 734303
    Elkies28.K28Z011.datum491.translatedRoot Elkies28.K28Z011.datum492.translatedRoot Elkies28.K28Z011.datum493.translatedRoot
    Elkies28.K28Z011.datum491.exponent Elkies28.K28Z011.datum492.exponent Elkies28.K28Z011.datum493.exponent
    Elkies28.K28Z011.datum491.root Elkies28.K28Z011.datum492.root Elkies28.K28Z011.datum493.root
    58908 58909 58910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum491 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum491 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum491 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum492 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum492 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum492 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum493 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum493 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum493 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143457) =
      [(58908, 2), (58909, 2), (58910, 2)])

/-- Fully split scalar CSR row 143458, above 734347. -/
theorem row_143458 : ordinaryPi (FullData.A.row (143458 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 734347) := ⟨Elkies28.K28Z011.datum495.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143458 : Fin 149155) 734347
    Elkies28.K28Z011.datum495.translatedRoot Elkies28.K28Z011.datum496.translatedRoot Elkies28.K28Z011.datum497.translatedRoot
    Elkies28.K28Z011.datum495.exponent Elkies28.K28Z011.datum496.exponent Elkies28.K28Z011.datum497.exponent
    Elkies28.K28Z011.datum495.root Elkies28.K28Z011.datum496.root Elkies28.K28Z011.datum497.root
    58912 58913 58914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum495 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum495 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum495 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum496 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum496 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum496 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum497 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum497 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum497 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143458) =
      [(58912, 2), (58913, 2), (58914, 2)])

/-- Fully split scalar CSR row 143459, above 734411. -/
theorem row_143459 : ordinaryPi (FullData.A.row (143459 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 734411) := ⟨Elkies28.K28Z011.datum500.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143459 : Fin 149155) 734411
    Elkies28.K28Z011.datum500.translatedRoot Elkies28.K28Z011.datum501.translatedRoot Elkies28.K28Z011.datum502.translatedRoot
    Elkies28.K28Z011.datum500.exponent Elkies28.K28Z011.datum501.exponent Elkies28.K28Z011.datum502.exponent
    Elkies28.K28Z011.datum500.root Elkies28.K28Z011.datum501.root Elkies28.K28Z011.datum502.root
    58917 58918 58919
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum500 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum500 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum500 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum501 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum501 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum501 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum502 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum502 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum502 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58919, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143459) =
      [(58917, 2), (58918, 2), (58919, 2)])

/-- Fully split scalar CSR row 143460, above 734737. -/
theorem row_143460 : ordinaryPi (FullData.A.row (143460 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 734737) := ⟨Elkies28.K28Z011.datum519.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143460 : Fin 149155) 734737
    Elkies28.K28Z011.datum519.translatedRoot Elkies28.K28Z011.datum520.translatedRoot Elkies28.K28Z011.datum521.translatedRoot
    Elkies28.K28Z011.datum519.exponent Elkies28.K28Z011.datum520.exponent Elkies28.K28Z011.datum521.exponent
    Elkies28.K28Z011.datum519.root Elkies28.K28Z011.datum520.root Elkies28.K28Z011.datum521.root
    58936 58937 58938
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum519 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum519 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum519 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum520 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum520 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum520 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum521 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum521 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum521 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58938, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143460) =
      [(58936, 2), (58937, 2), (58938, 2)])

/-- Fully split scalar CSR row 143461, above 734803. -/
theorem row_143461 : ordinaryPi (FullData.A.row (143461 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 734803) := ⟨Elkies28.K28Z011.datum524.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143461 : Fin 149155) 734803
    Elkies28.K28Z011.datum524.translatedRoot Elkies28.K28Z011.datum525.translatedRoot Elkies28.K28Z011.datum526.translatedRoot
    Elkies28.K28Z011.datum524.exponent Elkies28.K28Z011.datum525.exponent Elkies28.K28Z011.datum526.exponent
    Elkies28.K28Z011.datum524.root Elkies28.K28Z011.datum525.root Elkies28.K28Z011.datum526.root
    58941 58942 58943
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum524 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum524 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum524 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum525 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum525 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum525 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum526 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum526 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum526 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58943, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143461) =
      [(58941, 2), (58942, 2), (58943, 2)])

/-- Fully split scalar CSR row 143462, above 734897. -/
theorem row_143462 : ordinaryPi (FullData.A.row (143462 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 734897) := ⟨Elkies28.K28Z011.datum532.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143462 : Fin 149155) 734897
    Elkies28.K28Z011.datum532.translatedRoot Elkies28.K28Z011.datum533.translatedRoot Elkies28.K28Z011.datum534.translatedRoot
    Elkies28.K28Z011.datum532.exponent Elkies28.K28Z011.datum533.exponent Elkies28.K28Z011.datum534.exponent
    Elkies28.K28Z011.datum532.root Elkies28.K28Z011.datum533.root Elkies28.K28Z011.datum534.root
    58949 58950 58951
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum532 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum532 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum532 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum533 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum533 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum533 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum534 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum534 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum534 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58951, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143462) =
      [(58949, 2), (58950, 2), (58951, 2)])

/-- Fully split scalar CSR row 143463, above 734971. -/
theorem row_143463 : ordinaryPi (FullData.A.row (143463 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 734971) := ⟨Elkies28.K28Z011.datum537.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143463 : Fin 149155) 734971
    Elkies28.K28Z011.datum537.translatedRoot Elkies28.K28Z011.datum538.translatedRoot Elkies28.K28Z011.datum539.translatedRoot
    Elkies28.K28Z011.datum537.exponent Elkies28.K28Z011.datum538.exponent Elkies28.K28Z011.datum539.exponent
    Elkies28.K28Z011.datum537.root Elkies28.K28Z011.datum538.root Elkies28.K28Z011.datum539.root
    58954 58955 58956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum537 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum537 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum537 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum538 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum538 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum538 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum539 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum539 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum539 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143463) =
      [(58954, 2), (58955, 2), (58956, 2)])

/-- Fully split scalar CSR row 143464, above 735169. -/
theorem row_143464 : ordinaryPi (FullData.A.row (143464 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 735169) := ⟨Elkies28.K28Z011.datum546.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143464 : Fin 149155) 735169
    Elkies28.K28Z011.datum546.translatedRoot Elkies28.K28Z011.datum547.translatedRoot Elkies28.K28Z011.datum548.translatedRoot
    Elkies28.K28Z011.datum546.exponent Elkies28.K28Z011.datum547.exponent Elkies28.K28Z011.datum548.exponent
    Elkies28.K28Z011.datum546.root Elkies28.K28Z011.datum547.root Elkies28.K28Z011.datum548.root
    58963 58964 58965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum546 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum546 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum546 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum547 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum547 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum547 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum548 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum548 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum548 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143464) =
      [(58963, 2), (58964, 2), (58965, 2)])

/-- Fully split scalar CSR row 143465, above 735211. -/
theorem row_143465 : ordinaryPi (FullData.A.row (143465 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 735211) := ⟨Elkies28.K28Z011.datum552.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143465 : Fin 149155) 735211
    Elkies28.K28Z011.datum552.translatedRoot Elkies28.K28Z011.datum553.translatedRoot Elkies28.K28Z011.datum554.translatedRoot
    Elkies28.K28Z011.datum552.exponent Elkies28.K28Z011.datum553.exponent Elkies28.K28Z011.datum554.exponent
    Elkies28.K28Z011.datum552.root Elkies28.K28Z011.datum553.root Elkies28.K28Z011.datum554.root
    58969 58970 58971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum552 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum552 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum552 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum553 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum553 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum553 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum554 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum554 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum554 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143465) =
      [(58969, 2), (58970, 2), (58971, 2)])

/-- Fully split scalar CSR row 143466, above 735271. -/
theorem row_143466 : ordinaryPi (FullData.A.row (143466 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 735271) := ⟨Elkies28.K28Z011.datum556.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143466 : Fin 149155) 735271
    Elkies28.K28Z011.datum556.translatedRoot Elkies28.K28Z011.datum557.translatedRoot Elkies28.K28Z011.datum558.translatedRoot
    Elkies28.K28Z011.datum556.exponent Elkies28.K28Z011.datum557.exponent Elkies28.K28Z011.datum558.exponent
    Elkies28.K28Z011.datum556.root Elkies28.K28Z011.datum557.root Elkies28.K28Z011.datum558.root
    58973 58974 58975
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum556 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum556 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum556 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum557 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum557 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum557 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum558 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum558 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum558 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58975, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143466) =
      [(58973, 2), (58974, 2), (58975, 2)])

/-- Fully split scalar CSR row 143467, above 735283. -/
theorem row_143467 : ordinaryPi (FullData.A.row (143467 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 735283) := ⟨Elkies28.K28Z011.datum559.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143467 : Fin 149155) 735283
    Elkies28.K28Z011.datum559.translatedRoot Elkies28.K28Z011.datum560.translatedRoot Elkies28.K28Z011.datum561.translatedRoot
    Elkies28.K28Z011.datum559.exponent Elkies28.K28Z011.datum560.exponent Elkies28.K28Z011.datum561.exponent
    Elkies28.K28Z011.datum559.root Elkies28.K28Z011.datum560.root Elkies28.K28Z011.datum561.root
    58976 58977 58978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum559 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum559 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum559 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum560 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum560 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum560 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum561 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum561 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum561 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143467) =
      [(58976, 2), (58977, 2), (58978, 2)])

/-- Fully split scalar CSR row 143468, above 735421. -/
theorem row_143468 : ordinaryPi (FullData.A.row (143468 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 735421) := ⟨Elkies28.K28Z011.datum569.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143468 : Fin 149155) 735421
    Elkies28.K28Z011.datum569.translatedRoot Elkies28.K28Z011.datum570.translatedRoot Elkies28.K28Z011.datum571.translatedRoot
    Elkies28.K28Z011.datum569.exponent Elkies28.K28Z011.datum570.exponent Elkies28.K28Z011.datum571.exponent
    Elkies28.K28Z011.datum569.root Elkies28.K28Z011.datum570.root Elkies28.K28Z011.datum571.root
    58986 58987 58988
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum569 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum569 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum569 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum570 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum570 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum570 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum571 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum571 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum571 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58988, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143468) =
      [(58986, 2), (58987, 2), (58988, 2)])

/-- Fully split scalar CSR row 143469, above 735431. -/
theorem row_143469 : ordinaryPi (FullData.A.row (143469 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 735431) := ⟨Elkies28.K28Z011.datum572.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143469 : Fin 149155) 735431
    Elkies28.K28Z011.datum572.translatedRoot Elkies28.K28Z011.datum573.translatedRoot Elkies28.K28Z011.datum574.translatedRoot
    Elkies28.K28Z011.datum572.exponent Elkies28.K28Z011.datum573.exponent Elkies28.K28Z011.datum574.exponent
    Elkies28.K28Z011.datum572.root Elkies28.K28Z011.datum573.root Elkies28.K28Z011.datum574.root
    58989 58990 58991
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum572 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum572 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum572 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum573 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum573 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum573 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum574 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum574 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum574 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum574 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum574 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58991, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143469) =
      [(58989, 2), (58990, 2), (58991, 2)])

/-- Fully split scalar CSR row 143470, above 735491. -/
theorem row_143470 : ordinaryPi (FullData.A.row (143470 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 735491) := ⟨Elkies28.K28Z011.datum578.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143470 : Fin 149155) 735491
    Elkies28.K28Z011.datum578.translatedRoot Elkies28.K28Z011.datum579.translatedRoot Elkies28.K28Z011.datum580.translatedRoot
    Elkies28.K28Z011.datum578.exponent Elkies28.K28Z011.datum579.exponent Elkies28.K28Z011.datum580.exponent
    Elkies28.K28Z011.datum578.root Elkies28.K28Z011.datum579.root Elkies28.K28Z011.datum580.root
    58995 58996 58997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum578 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum578 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum578 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum579 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum579 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum579 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum580 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum580 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum580 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143470) =
      [(58995, 2), (58996, 2), (58997, 2)])

/-- Fully split scalar CSR row 143471, above 735653. -/
theorem row_143471 : ordinaryPi (FullData.A.row (143471 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 735653) := ⟨Elkies28.K28Z011.datum585.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143471 : Fin 149155) 735653
    Elkies28.K28Z011.datum585.translatedRoot Elkies28.K28Z011.datum586.translatedRoot Elkies28.K28Z011.datum587.translatedRoot
    Elkies28.K28Z011.datum585.exponent Elkies28.K28Z011.datum586.exponent Elkies28.K28Z011.datum587.exponent
    Elkies28.K28Z011.datum585.root Elkies28.K28Z011.datum586.root Elkies28.K28Z011.datum587.root
    59002 59003 59004
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum585 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum585 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum585 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum586 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum586 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum586 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum587 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum587 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum587 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59004, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143471) =
      [(59002, 2), (59003, 2), (59004, 2)])

/-- Fully split scalar CSR row 143472, above 735659. -/
theorem row_143472 : ordinaryPi (FullData.A.row (143472 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 735659) := ⟨Elkies28.K28Z011.datum588.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143472 : Fin 149155) 735659
    Elkies28.K28Z011.datum588.translatedRoot Elkies28.K28Z011.datum589.translatedRoot Elkies28.K28Z011.datum590.translatedRoot
    Elkies28.K28Z011.datum588.exponent Elkies28.K28Z011.datum589.exponent Elkies28.K28Z011.datum590.exponent
    Elkies28.K28Z011.datum588.root Elkies28.K28Z011.datum589.root Elkies28.K28Z011.datum590.root
    59005 59006 59007
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum588 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum588 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum588 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum589 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum589 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum589 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum590 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum590 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum590 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59007, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143472) =
      [(59005, 2), (59006, 2), (59007, 2)])

/-- Fully split scalar CSR row 143473, above 735733. -/
theorem row_143473 : ordinaryPi (FullData.A.row (143473 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 735733) := ⟨Elkies28.K28Z011.datum594.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143473 : Fin 149155) 735733
    Elkies28.K28Z011.datum594.translatedRoot Elkies28.K28Z011.datum595.translatedRoot Elkies28.K28Z011.datum596.translatedRoot
    Elkies28.K28Z011.datum594.exponent Elkies28.K28Z011.datum595.exponent Elkies28.K28Z011.datum596.exponent
    Elkies28.K28Z011.datum594.root Elkies28.K28Z011.datum595.root Elkies28.K28Z011.datum596.root
    59011 59012 59013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum594 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum594 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum594 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum595 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum595 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum595 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum596 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum596 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum596 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143473) =
      [(59011, 2), (59012, 2), (59013, 2)])

/-- Fully split scalar CSR row 143474, above 735821. -/
theorem row_143474 : ordinaryPi (FullData.A.row (143474 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 735821) := ⟨Elkies28.K28Z011.datum600.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143474 : Fin 149155) 735821
    Elkies28.K28Z011.datum600.translatedRoot Elkies28.K28Z011.datum601.translatedRoot Elkies28.K28Z011.datum602.translatedRoot
    Elkies28.K28Z011.datum600.exponent Elkies28.K28Z011.datum601.exponent Elkies28.K28Z011.datum602.exponent
    Elkies28.K28Z011.datum600.root Elkies28.K28Z011.datum601.root Elkies28.K28Z011.datum602.root
    59017 59018 59019
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum600 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum600 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum600 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum601 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum601 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum601 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum602 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum602 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum602 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59019, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143474) =
      [(59017, 2), (59018, 2), (59019, 2)])

/-- Fully split scalar CSR row 143475, above 735871. -/
theorem row_143475 : ordinaryPi (FullData.A.row (143475 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 735871) := ⟨Elkies28.K28Z011.datum605.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143475 : Fin 149155) 735871
    Elkies28.K28Z011.datum605.translatedRoot Elkies28.K28Z011.datum606.translatedRoot Elkies28.K28Z011.datum607.translatedRoot
    Elkies28.K28Z011.datum605.exponent Elkies28.K28Z011.datum606.exponent Elkies28.K28Z011.datum607.exponent
    Elkies28.K28Z011.datum605.root Elkies28.K28Z011.datum606.root Elkies28.K28Z011.datum607.root
    59022 59023 59024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum605 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum605 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum605 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum606 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum606 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum606 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum607 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum607 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum607 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143475) =
      [(59022, 2), (59023, 2), (59024, 2)])

/-- Fully split scalar CSR row 143476, above 735883. -/
theorem row_143476 : ordinaryPi (FullData.A.row (143476 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 735883) := ⟨Elkies28.K28Z011.datum609.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143476 : Fin 149155) 735883
    Elkies28.K28Z011.datum609.translatedRoot Elkies28.K28Z011.datum610.translatedRoot Elkies28.K28Z011.datum611.translatedRoot
    Elkies28.K28Z011.datum609.exponent Elkies28.K28Z011.datum610.exponent Elkies28.K28Z011.datum611.exponent
    Elkies28.K28Z011.datum609.root Elkies28.K28Z011.datum610.root Elkies28.K28Z011.datum611.root
    59026 59027 59028
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum609 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum609 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum609 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum610 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum610 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum610 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum611 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum611 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum611 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59028, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143476) =
      [(59026, 2), (59027, 2), (59028, 2)])

/-- Fully split scalar CSR row 143477, above 735937. -/
theorem row_143477 : ordinaryPi (FullData.A.row (143477 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 735937) := ⟨Elkies28.K28Z011.datum614.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143477 : Fin 149155) 735937
    Elkies28.K28Z011.datum614.translatedRoot Elkies28.K28Z011.datum615.translatedRoot Elkies28.K28Z011.datum616.translatedRoot
    Elkies28.K28Z011.datum614.exponent Elkies28.K28Z011.datum615.exponent Elkies28.K28Z011.datum616.exponent
    Elkies28.K28Z011.datum614.root Elkies28.K28Z011.datum615.root Elkies28.K28Z011.datum616.root
    59031 59032 59033
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum614 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum614 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum614 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum614 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum614 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum615 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum615 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum615 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum616 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum616 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum616 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59033, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143477) =
      [(59031, 2), (59032, 2), (59033, 2)])

/-- Fully split scalar CSR row 143478, above 736121. -/
theorem row_143478 : ordinaryPi (FullData.A.row (143478 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 736121) := ⟨Elkies28.K28Z011.datum628.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143478 : Fin 149155) 736121
    Elkies28.K28Z011.datum628.translatedRoot Elkies28.K28Z011.datum629.translatedRoot Elkies28.K28Z011.datum630.translatedRoot
    Elkies28.K28Z011.datum628.exponent Elkies28.K28Z011.datum629.exponent Elkies28.K28Z011.datum630.exponent
    Elkies28.K28Z011.datum628.root Elkies28.K28Z011.datum629.root Elkies28.K28Z011.datum630.root
    59045 59046 59047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum628 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum628 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum628 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum629 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum629 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum629 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum630 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum630 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum630 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143478) =
      [(59045, 2), (59046, 2), (59047, 2)])

/-- Fully split scalar CSR row 143479, above 736247. -/
theorem row_143479 : ordinaryPi (FullData.A.row (143479 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 736247) := ⟨Elkies28.K28Z011.datum633.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143479 : Fin 149155) 736247
    Elkies28.K28Z011.datum633.translatedRoot Elkies28.K28Z011.datum634.translatedRoot Elkies28.K28Z011.datum635.translatedRoot
    Elkies28.K28Z011.datum633.exponent Elkies28.K28Z011.datum634.exponent Elkies28.K28Z011.datum635.exponent
    Elkies28.K28Z011.datum633.root Elkies28.K28Z011.datum634.root Elkies28.K28Z011.datum635.root
    59050 59051 59052
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum633 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum633 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum633 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum634 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum634 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum634 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum635 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum635 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum635 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59052, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143479) =
      [(59050, 2), (59051, 2), (59052, 2)])

/-- Fully split scalar CSR row 143480, above 736357. -/
theorem row_143480 : ordinaryPi (FullData.A.row (143480 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 736357) := ⟨Elkies28.K28Z011.datum639.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143480 : Fin 149155) 736357
    Elkies28.K28Z011.datum639.translatedRoot Elkies28.K28Z011.datum640.translatedRoot Elkies28.K28Z011.datum641.translatedRoot
    Elkies28.K28Z011.datum639.exponent Elkies28.K28Z011.datum640.exponent Elkies28.K28Z011.datum641.exponent
    Elkies28.K28Z011.datum639.root Elkies28.K28Z011.datum640.root Elkies28.K28Z011.datum641.root
    59056 59057 59058
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum639 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum639 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum639 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum640 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum640 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum640 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum641 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum641 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum641 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59058, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143480) =
      [(59056, 2), (59057, 2), (59058, 2)])

/-- Fully split scalar CSR row 143481, above 736367. -/
theorem row_143481 : ordinaryPi (FullData.A.row (143481 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 736367) := ⟨Elkies28.K28Z011.datum642.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143481 : Fin 149155) 736367
    Elkies28.K28Z011.datum642.translatedRoot Elkies28.K28Z011.datum643.translatedRoot Elkies28.K28Z011.datum644.translatedRoot
    Elkies28.K28Z011.datum642.exponent Elkies28.K28Z011.datum643.exponent Elkies28.K28Z011.datum644.exponent
    Elkies28.K28Z011.datum642.root Elkies28.K28Z011.datum643.root Elkies28.K28Z011.datum644.root
    59059 59060 59061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum642 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum642 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum642 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum643 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum643 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum643 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum644 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum644 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum644 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143481) =
      [(59059, 2), (59060, 2), (59061, 2)])

/-- Fully split scalar CSR row 143482, above 736639. -/
theorem row_143482 : ordinaryPi (FullData.A.row (143482 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 736639) := ⟨Elkies28.K28Z011.datum656.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143482 : Fin 149155) 736639
    Elkies28.K28Z011.datum656.translatedRoot Elkies28.K28Z011.datum657.translatedRoot Elkies28.K28Z011.datum658.translatedRoot
    Elkies28.K28Z011.datum656.exponent Elkies28.K28Z011.datum657.exponent Elkies28.K28Z011.datum658.exponent
    Elkies28.K28Z011.datum656.root Elkies28.K28Z011.datum657.root Elkies28.K28Z011.datum658.root
    59073 59074 59075
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum656 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum656 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum656 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum657 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum657 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum657 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum658 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum658 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum658 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59075, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143482) =
      [(59073, 2), (59074, 2), (59075, 2)])

/-- Fully split scalar CSR row 143483, above 736691. -/
theorem row_143483 : ordinaryPi (FullData.A.row (143483 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 736691) := ⟨Elkies28.K28Z011.datum660.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143483 : Fin 149155) 736691
    Elkies28.K28Z011.datum660.translatedRoot Elkies28.K28Z011.datum661.translatedRoot Elkies28.K28Z011.datum662.translatedRoot
    Elkies28.K28Z011.datum660.exponent Elkies28.K28Z011.datum661.exponent Elkies28.K28Z011.datum662.exponent
    Elkies28.K28Z011.datum660.root Elkies28.K28Z011.datum661.root Elkies28.K28Z011.datum662.root
    59077 59078 59079
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum660 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum660 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum660 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum661 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum661 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum661 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum662 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum662 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum662 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59079, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143483) =
      [(59077, 2), (59078, 2), (59079, 2)])

/-- Fully split scalar CSR row 143484, above 736699. -/
theorem row_143484 : ordinaryPi (FullData.A.row (143484 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 736699) := ⟨Elkies28.K28Z011.datum663.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143484 : Fin 149155) 736699
    Elkies28.K28Z011.datum663.translatedRoot Elkies28.K28Z011.datum664.translatedRoot Elkies28.K28Z011.datum665.translatedRoot
    Elkies28.K28Z011.datum663.exponent Elkies28.K28Z011.datum664.exponent Elkies28.K28Z011.datum665.exponent
    Elkies28.K28Z011.datum663.root Elkies28.K28Z011.datum664.root Elkies28.K28Z011.datum665.root
    59080 59081 59082
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum663 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum663 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum663 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum664 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum664 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum664 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum665 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum665 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum665 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59082, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143484) =
      [(59080, 2), (59081, 2), (59082, 2)])

/-- Fully split scalar CSR row 143485, above 736793. -/
theorem row_143485 : ordinaryPi (FullData.A.row (143485 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 736793) := ⟨Elkies28.K28Z011.datum668.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143485 : Fin 149155) 736793
    Elkies28.K28Z011.datum668.translatedRoot Elkies28.K28Z011.datum669.translatedRoot Elkies28.K28Z011.datum670.translatedRoot
    Elkies28.K28Z011.datum668.exponent Elkies28.K28Z011.datum669.exponent Elkies28.K28Z011.datum670.exponent
    Elkies28.K28Z011.datum668.root Elkies28.K28Z011.datum669.root Elkies28.K28Z011.datum670.root
    59085 59086 59087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum668 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum668 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum668 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum669 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum669 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum669 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum670 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum670 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum670 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143485) =
      [(59085, 2), (59086, 2), (59087, 2)])

/-- Fully split scalar CSR row 143486, above 736903. -/
theorem row_143486 : ordinaryPi (FullData.A.row (143486 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 736903) := ⟨Elkies28.K28Z011.datum676.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143486 : Fin 149155) 736903
    Elkies28.K28Z011.datum676.translatedRoot Elkies28.K28Z011.datum677.translatedRoot Elkies28.K28Z011.datum678.translatedRoot
    Elkies28.K28Z011.datum676.exponent Elkies28.K28Z011.datum677.exponent Elkies28.K28Z011.datum678.exponent
    Elkies28.K28Z011.datum676.root Elkies28.K28Z011.datum677.root Elkies28.K28Z011.datum678.root
    59093 59094 59095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum676 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum676 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum676 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum677 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum677 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum677 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum678 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum678 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum678 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143486) =
      [(59093, 2), (59094, 2), (59095, 2)])

/-- Fully split scalar CSR row 143487, above 736993. -/
theorem row_143487 : ordinaryPi (FullData.A.row (143487 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 736993) := ⟨Elkies28.K28Z011.datum684.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143487 : Fin 149155) 736993
    Elkies28.K28Z011.datum684.translatedRoot Elkies28.K28Z011.datum685.translatedRoot Elkies28.K28Z011.datum686.translatedRoot
    Elkies28.K28Z011.datum684.exponent Elkies28.K28Z011.datum685.exponent Elkies28.K28Z011.datum686.exponent
    Elkies28.K28Z011.datum684.root Elkies28.K28Z011.datum685.root Elkies28.K28Z011.datum686.root
    59101 59102 59103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum684 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum684 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum684 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum685 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum685 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum685 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum686 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum686 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum686 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143487) =
      [(59101, 2), (59102, 2), (59103, 2)])

/-- Fully split scalar CSR row 143488, above 737053. -/
theorem row_143488 : ordinaryPi (FullData.A.row (143488 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 737053) := ⟨Elkies28.K28Z011.datum691.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143488 : Fin 149155) 737053
    Elkies28.K28Z011.datum691.translatedRoot Elkies28.K28Z011.datum692.translatedRoot Elkies28.K28Z011.datum693.translatedRoot
    Elkies28.K28Z011.datum691.exponent Elkies28.K28Z011.datum692.exponent Elkies28.K28Z011.datum693.exponent
    Elkies28.K28Z011.datum691.root Elkies28.K28Z011.datum692.root Elkies28.K28Z011.datum693.root
    59108 59109 59110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum691 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum691 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum691 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum692 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum692 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum692 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum693 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum693 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum693 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143488) =
      [(59108, 2), (59109, 2), (59110, 2)])

/-- Fully split scalar CSR row 143489, above 737179. -/
theorem row_143489 : ordinaryPi (FullData.A.row (143489 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 737179) := ⟨Elkies28.K28Z011.datum700.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143489 : Fin 149155) 737179
    Elkies28.K28Z011.datum700.translatedRoot Elkies28.K28Z011.datum701.translatedRoot Elkies28.K28Z011.datum702.translatedRoot
    Elkies28.K28Z011.datum700.exponent Elkies28.K28Z011.datum701.exponent Elkies28.K28Z011.datum702.exponent
    Elkies28.K28Z011.datum700.root Elkies28.K28Z011.datum701.root Elkies28.K28Z011.datum702.root
    59117 59118 59119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum700 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum700 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum700 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum701 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum701 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum701 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum702 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum702 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum702 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143489) =
      [(59117, 2), (59118, 2), (59119, 2)])

/-- Fully split scalar CSR row 143490, above 737293. -/
theorem row_143490 : ordinaryPi (FullData.A.row (143490 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 737293) := ⟨Elkies28.K28Z011.datum710.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143490 : Fin 149155) 737293
    Elkies28.K28Z011.datum710.translatedRoot Elkies28.K28Z011.datum711.translatedRoot Elkies28.K28Z011.datum712.translatedRoot
    Elkies28.K28Z011.datum710.exponent Elkies28.K28Z011.datum711.exponent Elkies28.K28Z011.datum712.exponent
    Elkies28.K28Z011.datum710.root Elkies28.K28Z011.datum711.root Elkies28.K28Z011.datum712.root
    59127 59128 59129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum710 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum710 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum710 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum711 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum711 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum711 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum712 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum712 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum712 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143490) =
      [(59127, 2), (59128, 2), (59129, 2)])

/-- Fully split scalar CSR row 143491, above 737423. -/
theorem row_143491 : ordinaryPi (FullData.A.row (143491 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 737423) := ⟨Elkies28.K28Z011.datum716.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143491 : Fin 149155) 737423
    Elkies28.K28Z011.datum716.translatedRoot Elkies28.K28Z011.datum717.translatedRoot Elkies28.K28Z011.datum718.translatedRoot
    Elkies28.K28Z011.datum716.exponent Elkies28.K28Z011.datum717.exponent Elkies28.K28Z011.datum718.exponent
    Elkies28.K28Z011.datum716.root Elkies28.K28Z011.datum717.root Elkies28.K28Z011.datum718.root
    59133 59134 59135
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum716 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum716 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum716 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum717 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum717 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum717 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum718 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum718 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum718 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59135, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143491) =
      [(59133, 2), (59134, 2), (59135, 2)])

/-- Fully split scalar CSR row 143492, above 737663. -/
theorem row_143492 : ordinaryPi (FullData.A.row (143492 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 737663) := ⟨Elkies28.K28Z011.datum733.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143492 : Fin 149155) 737663
    Elkies28.K28Z011.datum733.translatedRoot Elkies28.K28Z011.datum734.translatedRoot Elkies28.K28Z011.datum735.translatedRoot
    Elkies28.K28Z011.datum733.exponent Elkies28.K28Z011.datum734.exponent Elkies28.K28Z011.datum735.exponent
    Elkies28.K28Z011.datum733.root Elkies28.K28Z011.datum734.root Elkies28.K28Z011.datum735.root
    59150 59151 59152
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum733 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum733 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum733 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum734 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum734 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum734 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum735 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum735 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum735 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59152, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143492) =
      [(59150, 2), (59151, 2), (59152, 2)])

/-- Fully split scalar CSR row 143493, above 737753. -/
theorem row_143493 : ordinaryPi (FullData.A.row (143493 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 737753) := ⟨Elkies28.K28Z011.datum740.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143493 : Fin 149155) 737753
    Elkies28.K28Z011.datum740.translatedRoot Elkies28.K28Z011.datum741.translatedRoot Elkies28.K28Z011.datum742.translatedRoot
    Elkies28.K28Z011.datum740.exponent Elkies28.K28Z011.datum741.exponent Elkies28.K28Z011.datum742.exponent
    Elkies28.K28Z011.datum740.root Elkies28.K28Z011.datum741.root Elkies28.K28Z011.datum742.root
    59157 59158 59159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum740 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum740 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum740 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum741 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum741 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum741 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum742 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum742 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum742 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143493) =
      [(59157, 2), (59158, 2), (59159, 2)])

/-- Fully split scalar CSR row 143494, above 738053. -/
theorem row_143494 : ordinaryPi (FullData.A.row (143494 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 738053) := ⟨Elkies28.K28Z011.datum760.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143494 : Fin 149155) 738053
    Elkies28.K28Z011.datum760.translatedRoot Elkies28.K28Z011.datum761.translatedRoot Elkies28.K28Z011.datum762.translatedRoot
    Elkies28.K28Z011.datum760.exponent Elkies28.K28Z011.datum761.exponent Elkies28.K28Z011.datum762.exponent
    Elkies28.K28Z011.datum760.root Elkies28.K28Z011.datum761.root Elkies28.K28Z011.datum762.root
    59177 59178 59179
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum760 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum760 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum760 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum761 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum761 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum761 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum762 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum762 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum762 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59179, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143494) =
      [(59177, 2), (59178, 2), (59179, 2)])

/-- Fully split scalar CSR row 143495, above 738151. -/
theorem row_143495 : ordinaryPi (FullData.A.row (143495 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 738151) := ⟨Elkies28.K28Z011.datum765.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143495 : Fin 149155) 738151
    Elkies28.K28Z011.datum765.translatedRoot Elkies28.K28Z011.datum766.translatedRoot Elkies28.K28Z011.datum767.translatedRoot
    Elkies28.K28Z011.datum765.exponent Elkies28.K28Z011.datum766.exponent Elkies28.K28Z011.datum767.exponent
    Elkies28.K28Z011.datum765.root Elkies28.K28Z011.datum766.root Elkies28.K28Z011.datum767.root
    59182 59183 59184
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum765 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum765 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum765 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum766 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum766 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum766 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum767 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum767 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum767 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59184, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143495) =
      [(59182, 2), (59183, 2), (59184, 2)])

/-- Fully split scalar CSR row 143496, above 738217. -/
theorem row_143496 : ordinaryPi (FullData.A.row (143496 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 738217) := ⟨Elkies28.K28Z011.datum769.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143496 : Fin 149155) 738217
    Elkies28.K28Z011.datum769.translatedRoot Elkies28.K28Z011.datum770.translatedRoot Elkies28.K28Z011.datum771.translatedRoot
    Elkies28.K28Z011.datum769.exponent Elkies28.K28Z011.datum770.exponent Elkies28.K28Z011.datum771.exponent
    Elkies28.K28Z011.datum769.root Elkies28.K28Z011.datum770.root Elkies28.K28Z011.datum771.root
    59186 59187 59188
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum769 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum769 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum769 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum770 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum770 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum770 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum771 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum771 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum771 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59188, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143496) =
      [(59186, 2), (59187, 2), (59188, 2)])

/-- Fully split scalar CSR row 143497, above 738301. -/
theorem row_143497 : ordinaryPi (FullData.A.row (143497 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 738301) := ⟨Elkies28.K28Z011.datum774.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143497 : Fin 149155) 738301
    Elkies28.K28Z011.datum774.translatedRoot Elkies28.K28Z011.datum775.translatedRoot Elkies28.K28Z011.datum776.translatedRoot
    Elkies28.K28Z011.datum774.exponent Elkies28.K28Z011.datum775.exponent Elkies28.K28Z011.datum776.exponent
    Elkies28.K28Z011.datum774.root Elkies28.K28Z011.datum775.root Elkies28.K28Z011.datum776.root
    59191 59192 59193
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum774 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum774 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum774 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum775 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum775 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum775 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum776 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum776 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum776 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59193, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143497) =
      [(59191, 2), (59192, 2), (59193, 2)])

/-- Fully split scalar CSR row 143498, above 738341. -/
theorem row_143498 : ordinaryPi (FullData.A.row (143498 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 738341) := ⟨Elkies28.K28Z011.datum779.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143498 : Fin 149155) 738341
    Elkies28.K28Z011.datum779.translatedRoot Elkies28.K28Z011.datum780.translatedRoot Elkies28.K28Z011.datum781.translatedRoot
    Elkies28.K28Z011.datum779.exponent Elkies28.K28Z011.datum780.exponent Elkies28.K28Z011.datum781.exponent
    Elkies28.K28Z011.datum779.root Elkies28.K28Z011.datum780.root Elkies28.K28Z011.datum781.root
    59196 59197 59198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum779 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum779 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum779 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum780 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum780 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum780 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum781 ∈ Elkies28.K28C295.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum781 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum781 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143498) =
      [(59196, 2), (59197, 2), (59198, 2)])

/-- Fully split scalar CSR row 143499, above 738383. -/
theorem row_143499 : ordinaryPi (FullData.A.row (143499 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 738383) := ⟨Elkies28.K28Z011.datum784.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143499 : Fin 149155) 738383
    Elkies28.K28Z011.datum784.translatedRoot Elkies28.K28Z011.datum785.translatedRoot Elkies28.K28Z011.datum786.translatedRoot
    Elkies28.K28Z011.datum784.exponent Elkies28.K28Z011.datum785.exponent Elkies28.K28Z011.datum786.exponent
    Elkies28.K28Z011.datum784.root Elkies28.K28Z011.datum785.root Elkies28.K28Z011.datum786.root
    59201 59202 59203
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum784 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum784 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum784 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum785 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum785 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum785 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum786 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum786 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum786 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59203, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143499) =
      [(59201, 2), (59202, 2), (59203, 2)])

/-- Fully split scalar CSR row 143500, above 738391. -/
theorem row_143500 : ordinaryPi (FullData.A.row (143500 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 738391) := ⟨Elkies28.K28Z011.datum787.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143500 : Fin 149155) 738391
    Elkies28.K28Z011.datum787.translatedRoot Elkies28.K28Z011.datum788.translatedRoot Elkies28.K28Z011.datum789.translatedRoot
    Elkies28.K28Z011.datum787.exponent Elkies28.K28Z011.datum788.exponent Elkies28.K28Z011.datum789.exponent
    Elkies28.K28Z011.datum787.root Elkies28.K28Z011.datum788.root Elkies28.K28Z011.datum789.root
    59204 59205 59206
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum787 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum787 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum787 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum788 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum788 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum788 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum789 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum789 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum789 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59206, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143500) =
      [(59204, 2), (59205, 2), (59206, 2)])

/-- Fully split scalar CSR row 143501, above 738523. -/
theorem row_143501 : ordinaryPi (FullData.A.row (143501 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 738523) := ⟨Elkies28.K28Z011.datum795.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143501 : Fin 149155) 738523
    Elkies28.K28Z011.datum795.translatedRoot Elkies28.K28Z011.datum796.translatedRoot Elkies28.K28Z011.datum797.translatedRoot
    Elkies28.K28Z011.datum795.exponent Elkies28.K28Z011.datum796.exponent Elkies28.K28Z011.datum797.exponent
    Elkies28.K28Z011.datum795.root Elkies28.K28Z011.datum796.root Elkies28.K28Z011.datum797.root
    59212 59213 59214
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum795 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum795 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum795 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum796 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum796 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum796 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum797 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum797 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum797 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59214, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143501) =
      [(59212, 2), (59213, 2), (59214, 2)])

/-- Fully split scalar CSR row 143502, above 738713. -/
theorem row_143502 : ordinaryPi (FullData.A.row (143502 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 738713) := ⟨Elkies28.K28Z011.datum803.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143502 : Fin 149155) 738713
    Elkies28.K28Z011.datum803.translatedRoot Elkies28.K28Z011.datum804.translatedRoot Elkies28.K28Z011.datum805.translatedRoot
    Elkies28.K28Z011.datum803.exponent Elkies28.K28Z011.datum804.exponent Elkies28.K28Z011.datum805.exponent
    Elkies28.K28Z011.datum803.root Elkies28.K28Z011.datum804.root Elkies28.K28Z011.datum805.root
    59220 59221 59222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum803 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum803 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum803 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum804 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum804 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum804 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum805 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum805 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum805 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143502) =
      [(59220, 2), (59221, 2), (59222, 2)])

/-- Fully split scalar CSR row 143503, above 738863. -/
theorem row_143503 : ordinaryPi (FullData.A.row (143503 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 738863) := ⟨Elkies28.K28Z011.datum812.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143503 : Fin 149155) 738863
    Elkies28.K28Z011.datum812.translatedRoot Elkies28.K28Z011.datum813.translatedRoot Elkies28.K28Z011.datum814.translatedRoot
    Elkies28.K28Z011.datum812.exponent Elkies28.K28Z011.datum813.exponent Elkies28.K28Z011.datum814.exponent
    Elkies28.K28Z011.datum812.root Elkies28.K28Z011.datum813.root Elkies28.K28Z011.datum814.root
    59229 59230 59231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum812 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum812 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum812 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum813 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum813 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum813 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum814 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum814 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum814 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143503) =
      [(59229, 2), (59230, 2), (59231, 2)])

/-- Fully split scalar CSR row 143504, above 738977. -/
theorem row_143504 : ordinaryPi (FullData.A.row (143504 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 738977) := ⟨Elkies28.K28Z011.datum820.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143504 : Fin 149155) 738977
    Elkies28.K28Z011.datum820.translatedRoot Elkies28.K28Z011.datum821.translatedRoot Elkies28.K28Z011.datum822.translatedRoot
    Elkies28.K28Z011.datum820.exponent Elkies28.K28Z011.datum821.exponent Elkies28.K28Z011.datum822.exponent
    Elkies28.K28Z011.datum820.root Elkies28.K28Z011.datum821.root Elkies28.K28Z011.datum822.root
    59237 59238 59239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum820 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum820 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum820 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum821 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum821 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum821 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum822 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum822 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum822 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143504) =
      [(59237, 2), (59238, 2), (59239, 2)])

/-- Fully split scalar CSR row 143505, above 739051. -/
theorem row_143505 : ordinaryPi (FullData.A.row (143505 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739051) := ⟨Elkies28.K28Z011.datum824.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143505 : Fin 149155) 739051
    Elkies28.K28Z011.datum824.translatedRoot Elkies28.K28Z011.datum825.translatedRoot Elkies28.K28Z011.datum826.translatedRoot
    Elkies28.K28Z011.datum824.exponent Elkies28.K28Z011.datum825.exponent Elkies28.K28Z011.datum826.exponent
    Elkies28.K28Z011.datum824.root Elkies28.K28Z011.datum825.root Elkies28.K28Z011.datum826.root
    59241 59242 59243
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum824 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum824 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum824 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum825 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum825 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum825 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum826 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum826 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum826 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59243, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143505) =
      [(59241, 2), (59242, 2), (59243, 2)])

/-- Fully split scalar CSR row 143506, above 739061. -/
theorem row_143506 : ordinaryPi (FullData.A.row (143506 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739061) := ⟨Elkies28.K28Z011.datum827.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143506 : Fin 149155) 739061
    Elkies28.K28Z011.datum827.translatedRoot Elkies28.K28Z011.datum828.translatedRoot Elkies28.K28Z011.datum829.translatedRoot
    Elkies28.K28Z011.datum827.exponent Elkies28.K28Z011.datum828.exponent Elkies28.K28Z011.datum829.exponent
    Elkies28.K28Z011.datum827.root Elkies28.K28Z011.datum828.root Elkies28.K28Z011.datum829.root
    59244 59245 59246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum827 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum827 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum827 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum828 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum828 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum828 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum829 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum829 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum829 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143506) =
      [(59244, 2), (59245, 2), (59246, 2)])

/-- Fully split scalar CSR row 143507, above 739153. -/
theorem row_143507 : ordinaryPi (FullData.A.row (143507 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739153) := ⟨Elkies28.K28Z011.datum834.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143507 : Fin 149155) 739153
    Elkies28.K28Z011.datum834.translatedRoot Elkies28.K28Z011.datum835.translatedRoot Elkies28.K28Z011.datum836.translatedRoot
    Elkies28.K28Z011.datum834.exponent Elkies28.K28Z011.datum835.exponent Elkies28.K28Z011.datum836.exponent
    Elkies28.K28Z011.datum834.root Elkies28.K28Z011.datum835.root Elkies28.K28Z011.datum836.root
    59251 59252 59253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum834 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum834 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum834 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum835 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum835 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum835 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum836 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum836 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum836 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143507) =
      [(59251, 2), (59252, 2), (59253, 2)])

/-- Fully split scalar CSR row 143508, above 739217. -/
theorem row_143508 : ordinaryPi (FullData.A.row (143508 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739217) := ⟨Elkies28.K28Z011.datum838.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143508 : Fin 149155) 739217
    Elkies28.K28Z011.datum838.translatedRoot Elkies28.K28Z011.datum839.translatedRoot Elkies28.K28Z011.datum840.translatedRoot
    Elkies28.K28Z011.datum838.exponent Elkies28.K28Z011.datum839.exponent Elkies28.K28Z011.datum840.exponent
    Elkies28.K28Z011.datum838.root Elkies28.K28Z011.datum839.root Elkies28.K28Z011.datum840.root
    59255 59256 59257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum838 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum838 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum838 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum839 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum839 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum839 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum840 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum840 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum840 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143508) =
      [(59255, 2), (59256, 2), (59257, 2)])

/-- Fully split scalar CSR row 143509, above 739241. -/
theorem row_143509 : ordinaryPi (FullData.A.row (143509 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739241) := ⟨Elkies28.K28Z011.datum841.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143509 : Fin 149155) 739241
    Elkies28.K28Z011.datum841.translatedRoot Elkies28.K28Z011.datum842.translatedRoot Elkies28.K28Z011.datum843.translatedRoot
    Elkies28.K28Z011.datum841.exponent Elkies28.K28Z011.datum842.exponent Elkies28.K28Z011.datum843.exponent
    Elkies28.K28Z011.datum841.root Elkies28.K28Z011.datum842.root Elkies28.K28Z011.datum843.root
    59258 59259 59260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum841 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum841 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum841 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum842 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum842 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum842 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum843 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum843 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum843 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143509) =
      [(59258, 2), (59259, 2), (59260, 2)])

/-- Fully split scalar CSR row 143510, above 739253. -/
theorem row_143510 : ordinaryPi (FullData.A.row (143510 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739253) := ⟨Elkies28.K28Z011.datum844.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143510 : Fin 149155) 739253
    Elkies28.K28Z011.datum844.translatedRoot Elkies28.K28Z011.datum845.translatedRoot Elkies28.K28Z011.datum846.translatedRoot
    Elkies28.K28Z011.datum844.exponent Elkies28.K28Z011.datum845.exponent Elkies28.K28Z011.datum846.exponent
    Elkies28.K28Z011.datum844.root Elkies28.K28Z011.datum845.root Elkies28.K28Z011.datum846.root
    59261 59262 59263
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum844 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum844 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum844 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum845 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum845 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum845 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum846 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum846 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum846 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59263, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143510) =
      [(59261, 2), (59262, 2), (59263, 2)])

/-- Fully split scalar CSR row 143511, above 739273. -/
theorem row_143511 : ordinaryPi (FullData.A.row (143511 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739273) := ⟨Elkies28.K28Z011.datum847.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143511 : Fin 149155) 739273
    Elkies28.K28Z011.datum847.translatedRoot Elkies28.K28Z011.datum848.translatedRoot Elkies28.K28Z011.datum849.translatedRoot
    Elkies28.K28Z011.datum847.exponent Elkies28.K28Z011.datum848.exponent Elkies28.K28Z011.datum849.exponent
    Elkies28.K28Z011.datum847.root Elkies28.K28Z011.datum848.root Elkies28.K28Z011.datum849.root
    59264 59265 59266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum847 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum847 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum847 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum848 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum848 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum848 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum849 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum849 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum849 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143511) =
      [(59264, 2), (59265, 2), (59266, 2)])

/-- Fully split scalar CSR row 143512, above 739303. -/
theorem row_143512 : ordinaryPi (FullData.A.row (143512 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739303) := ⟨Elkies28.K28Z011.datum851.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143512 : Fin 149155) 739303
    Elkies28.K28Z011.datum851.translatedRoot Elkies28.K28Z011.datum852.translatedRoot Elkies28.K28Z011.datum853.translatedRoot
    Elkies28.K28Z011.datum851.exponent Elkies28.K28Z011.datum852.exponent Elkies28.K28Z011.datum853.exponent
    Elkies28.K28Z011.datum851.root Elkies28.K28Z011.datum852.root Elkies28.K28Z011.datum853.root
    59268 59269 59270
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum851 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum851 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum851 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum852 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum852 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum852 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum853 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum853 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum853 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59270, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143512) =
      [(59268, 2), (59269, 2), (59270, 2)])

/-- Fully split scalar CSR row 143513, above 739307. -/
theorem row_143513 : ordinaryPi (FullData.A.row (143513 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739307) := ⟨Elkies28.K28Z011.datum854.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143513 : Fin 149155) 739307
    Elkies28.K28Z011.datum854.translatedRoot Elkies28.K28Z011.datum855.translatedRoot Elkies28.K28Z011.datum856.translatedRoot
    Elkies28.K28Z011.datum854.exponent Elkies28.K28Z011.datum855.exponent Elkies28.K28Z011.datum856.exponent
    Elkies28.K28Z011.datum854.root Elkies28.K28Z011.datum855.root Elkies28.K28Z011.datum856.root
    59271 59272 59273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum854 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum854 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum854 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum855 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum855 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum855 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum856 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum856 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum856 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143513) =
      [(59271, 2), (59272, 2), (59273, 2)])

/-- Fully split scalar CSR row 143514, above 739433. -/
theorem row_143514 : ordinaryPi (FullData.A.row (143514 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739433) := ⟨Elkies28.K28Z011.datum865.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143514 : Fin 149155) 739433
    Elkies28.K28Z011.datum865.translatedRoot Elkies28.K28Z011.datum866.translatedRoot Elkies28.K28Z011.datum867.translatedRoot
    Elkies28.K28Z011.datum865.exponent Elkies28.K28Z011.datum866.exponent Elkies28.K28Z011.datum867.exponent
    Elkies28.K28Z011.datum865.root Elkies28.K28Z011.datum866.root Elkies28.K28Z011.datum867.root
    59282 59283 59284
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum865 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum865 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum865 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum866 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum866 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum866 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum867 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum867 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum867 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59284, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143514) =
      [(59282, 2), (59283, 2), (59284, 2)])

/-- Fully split scalar CSR row 143515, above 739493. -/
theorem row_143515 : ordinaryPi (FullData.A.row (143515 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739493) := ⟨Elkies28.K28Z011.datum869.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143515 : Fin 149155) 739493
    Elkies28.K28Z011.datum869.translatedRoot Elkies28.K28Z011.datum870.translatedRoot Elkies28.K28Z011.datum871.translatedRoot
    Elkies28.K28Z011.datum869.exponent Elkies28.K28Z011.datum870.exponent Elkies28.K28Z011.datum871.exponent
    Elkies28.K28Z011.datum869.root Elkies28.K28Z011.datum870.root Elkies28.K28Z011.datum871.root
    59286 59287 59288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum869 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum869 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum869 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum870 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum870 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum870 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum871 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum871 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum871 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143515) =
      [(59286, 2), (59287, 2), (59288, 2)])

/-- Fully split scalar CSR row 143516, above 739507. -/
theorem row_143516 : ordinaryPi (FullData.A.row (143516 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739507) := ⟨Elkies28.K28Z011.datum872.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143516 : Fin 149155) 739507
    Elkies28.K28Z011.datum872.translatedRoot Elkies28.K28Z011.datum873.translatedRoot Elkies28.K28Z011.datum874.translatedRoot
    Elkies28.K28Z011.datum872.exponent Elkies28.K28Z011.datum873.exponent Elkies28.K28Z011.datum874.exponent
    Elkies28.K28Z011.datum872.root Elkies28.K28Z011.datum873.root Elkies28.K28Z011.datum874.root
    59289 59290 59291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum872 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum872 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum872 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum873 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum873 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum873 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum874 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum874 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum874 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143516) =
      [(59289, 2), (59290, 2), (59291, 2)])

/-- Fully split scalar CSR row 143517, above 739513. -/
theorem row_143517 : ordinaryPi (FullData.A.row (143517 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739513) := ⟨Elkies28.K28Z011.datum876.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143517 : Fin 149155) 739513
    Elkies28.K28Z011.datum876.translatedRoot Elkies28.K28Z011.datum877.translatedRoot Elkies28.K28Z011.datum878.translatedRoot
    Elkies28.K28Z011.datum876.exponent Elkies28.K28Z011.datum877.exponent Elkies28.K28Z011.datum878.exponent
    Elkies28.K28Z011.datum876.root Elkies28.K28Z011.datum877.root Elkies28.K28Z011.datum878.root
    59293 59294 59295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum876 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum876 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum876 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum877 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum877 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum877 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum878 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum878 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum878 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143517) =
      [(59293, 2), (59294, 2), (59295, 2)])

/-- Fully split scalar CSR row 143518, above 739553. -/
theorem row_143518 : ordinaryPi (FullData.A.row (143518 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739553) := ⟨Elkies28.K28Z011.datum880.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143518 : Fin 149155) 739553
    Elkies28.K28Z011.datum880.translatedRoot Elkies28.K28Z011.datum881.translatedRoot Elkies28.K28Z011.datum882.translatedRoot
    Elkies28.K28Z011.datum880.exponent Elkies28.K28Z011.datum881.exponent Elkies28.K28Z011.datum882.exponent
    Elkies28.K28Z011.datum880.root Elkies28.K28Z011.datum881.root Elkies28.K28Z011.datum882.root
    59297 59298 59299
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum880 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum880 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum880 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum881 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum881 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum881 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum882 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum882 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum882 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59299, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143518) =
      [(59297, 2), (59298, 2), (59299, 2)])

/-- Fully split scalar CSR row 143519, above 739723. -/
theorem row_143519 : ordinaryPi (FullData.A.row (143519 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739723) := ⟨Elkies28.K28Z011.datum888.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143519 : Fin 149155) 739723
    Elkies28.K28Z011.datum888.translatedRoot Elkies28.K28Z011.datum889.translatedRoot Elkies28.K28Z011.datum890.translatedRoot
    Elkies28.K28Z011.datum888.exponent Elkies28.K28Z011.datum889.exponent Elkies28.K28Z011.datum890.exponent
    Elkies28.K28Z011.datum888.root Elkies28.K28Z011.datum889.root Elkies28.K28Z011.datum890.root
    59305 59306 59307
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum888 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum888 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum888 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum889 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum889 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum889 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum890 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum890 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum890 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59307, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143519) =
      [(59305, 2), (59306, 2), (59307, 2)])

/-- Fully split scalar CSR row 143520, above 739957. -/
theorem row_143520 : ordinaryPi (FullData.A.row (143520 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 739957) := ⟨Elkies28.K28Z011.datum899.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143520 : Fin 149155) 739957
    Elkies28.K28Z011.datum899.translatedRoot Elkies28.K28Z011.datum900.translatedRoot Elkies28.K28Z011.datum901.translatedRoot
    Elkies28.K28Z011.datum899.exponent Elkies28.K28Z011.datum900.exponent Elkies28.K28Z011.datum901.exponent
    Elkies28.K28Z011.datum899.root Elkies28.K28Z011.datum900.root Elkies28.K28Z011.datum901.root
    59316 59317 59318
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum899 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum899 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum899 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum900 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum900 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum900 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum901 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum901 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum901 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59318, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143520) =
      [(59316, 2), (59317, 2), (59318, 2)])

/-- Fully split scalar CSR row 143521, above 740099. -/
theorem row_143521 : ordinaryPi (FullData.A.row (143521 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 740099) := ⟨Elkies28.K28Z011.datum906.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143521 : Fin 149155) 740099
    Elkies28.K28Z011.datum906.translatedRoot Elkies28.K28Z011.datum907.translatedRoot Elkies28.K28Z011.datum908.translatedRoot
    Elkies28.K28Z011.datum906.exponent Elkies28.K28Z011.datum907.exponent Elkies28.K28Z011.datum908.exponent
    Elkies28.K28Z011.datum906.root Elkies28.K28Z011.datum907.root Elkies28.K28Z011.datum908.root
    59323 59324 59325
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum906 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum906 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum906 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum907 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum907 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum907 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum908 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum908 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum908 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59325, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143521) =
      [(59323, 2), (59324, 2), (59325, 2)])

/-- Fully split scalar CSR row 143522, above 740171. -/
theorem row_143522 : ordinaryPi (FullData.A.row (143522 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 740171) := ⟨Elkies28.K28Z011.datum913.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143522 : Fin 149155) 740171
    Elkies28.K28Z011.datum913.translatedRoot Elkies28.K28Z011.datum914.translatedRoot Elkies28.K28Z011.datum915.translatedRoot
    Elkies28.K28Z011.datum913.exponent Elkies28.K28Z011.datum914.exponent Elkies28.K28Z011.datum915.exponent
    Elkies28.K28Z011.datum913.root Elkies28.K28Z011.datum914.root Elkies28.K28Z011.datum915.root
    59330 59331 59332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum913 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum913 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum913 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum914 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum914 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum914 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum915 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum915 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum915 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143522) =
      [(59330, 2), (59331, 2), (59332, 2)])

/-- Fully split scalar CSR row 143523, above 740303. -/
theorem row_143523 : ordinaryPi (FullData.A.row (143523 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 740303) := ⟨Elkies28.K28Z011.datum922.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143523 : Fin 149155) 740303
    Elkies28.K28Z011.datum922.translatedRoot Elkies28.K28Z011.datum923.translatedRoot Elkies28.K28Z011.datum924.translatedRoot
    Elkies28.K28Z011.datum922.exponent Elkies28.K28Z011.datum923.exponent Elkies28.K28Z011.datum924.exponent
    Elkies28.K28Z011.datum922.root Elkies28.K28Z011.datum923.root Elkies28.K28Z011.datum924.root
    59339 59340 59341
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum922 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum922 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum922 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum923 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum923 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum923 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum924 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum924 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum924 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59341, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143523) =
      [(59339, 2), (59340, 2), (59341, 2)])

/-- Fully split scalar CSR row 143524, above 740351. -/
theorem row_143524 : ordinaryPi (FullData.A.row (143524 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 740351) := ⟨Elkies28.K28Z011.datum928.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143524 : Fin 149155) 740351
    Elkies28.K28Z011.datum928.translatedRoot Elkies28.K28Z011.datum929.translatedRoot Elkies28.K28Z011.datum930.translatedRoot
    Elkies28.K28Z011.datum928.exponent Elkies28.K28Z011.datum929.exponent Elkies28.K28Z011.datum930.exponent
    Elkies28.K28Z011.datum928.root Elkies28.K28Z011.datum929.root Elkies28.K28Z011.datum930.root
    59345 59346 59347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum928 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum928 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum928 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum929 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum929 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum929 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum930 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum930 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum930 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143524) =
      [(59345, 2), (59346, 2), (59347, 2)])

/-- Fully split scalar CSR row 143525, above 740561. -/
theorem row_143525 : ordinaryPi (FullData.A.row (143525 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 740561) := ⟨Elkies28.K28Z011.datum939.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143525 : Fin 149155) 740561
    Elkies28.K28Z011.datum939.translatedRoot Elkies28.K28Z011.datum940.translatedRoot Elkies28.K28Z011.datum941.translatedRoot
    Elkies28.K28Z011.datum939.exponent Elkies28.K28Z011.datum940.exponent Elkies28.K28Z011.datum941.exponent
    Elkies28.K28Z011.datum939.root Elkies28.K28Z011.datum940.root Elkies28.K28Z011.datum941.root
    59356 59357 59358
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum939 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum939 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum939 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum940 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum940 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum940 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum941 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum941 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum941 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59358, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143525) =
      [(59356, 2), (59357, 2), (59358, 2)])

/-- Fully split scalar CSR row 143526, above 740581. -/
theorem row_143526 : ordinaryPi (FullData.A.row (143526 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 740581) := ⟨Elkies28.K28Z011.datum942.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143526 : Fin 149155) 740581
    Elkies28.K28Z011.datum942.translatedRoot Elkies28.K28Z011.datum943.translatedRoot Elkies28.K28Z011.datum944.translatedRoot
    Elkies28.K28Z011.datum942.exponent Elkies28.K28Z011.datum943.exponent Elkies28.K28Z011.datum944.exponent
    Elkies28.K28Z011.datum942.root Elkies28.K28Z011.datum943.root Elkies28.K28Z011.datum944.root
    59359 59360 59361
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum942 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum942 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum942 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum943 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum943 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum943 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum944 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum944 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum944 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59361, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143526) =
      [(59359, 2), (59360, 2), (59361, 2)])

/-- Fully split scalar CSR row 143527, above 740651. -/
theorem row_143527 : ordinaryPi (FullData.A.row (143527 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 740651) := ⟨Elkies28.K28Z011.datum946.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143527 : Fin 149155) 740651
    Elkies28.K28Z011.datum946.translatedRoot Elkies28.K28Z011.datum947.translatedRoot Elkies28.K28Z011.datum948.translatedRoot
    Elkies28.K28Z011.datum946.exponent Elkies28.K28Z011.datum947.exponent Elkies28.K28Z011.datum948.exponent
    Elkies28.K28Z011.datum946.root Elkies28.K28Z011.datum947.root Elkies28.K28Z011.datum948.root
    59363 59364 59365
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum946 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum946 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum946 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum947 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum947 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum947 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum948 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum948 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum948 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59365, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143527) =
      [(59363, 2), (59364, 2), (59365, 2)])

/-- Fully split scalar CSR row 143528, above 740737. -/
theorem row_143528 : ordinaryPi (FullData.A.row (143528 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 740737) := ⟨Elkies28.K28Z011.datum952.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143528 : Fin 149155) 740737
    Elkies28.K28Z011.datum952.translatedRoot Elkies28.K28Z011.datum953.translatedRoot Elkies28.K28Z011.datum954.translatedRoot
    Elkies28.K28Z011.datum952.exponent Elkies28.K28Z011.datum953.exponent Elkies28.K28Z011.datum954.exponent
    Elkies28.K28Z011.datum952.root Elkies28.K28Z011.datum953.root Elkies28.K28Z011.datum954.root
    59369 59370 59371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum952 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum952 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum952 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum953 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum953 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum953 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum954 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum954 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum954 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143528) =
      [(59369, 2), (59370, 2), (59371, 2)])

/-- Fully split scalar CSR row 143529, above 740897. -/
theorem row_143529 : ordinaryPi (FullData.A.row (143529 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 740897) := ⟨Elkies28.K28Z011.datum959.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143529 : Fin 149155) 740897
    Elkies28.K28Z011.datum959.translatedRoot Elkies28.K28Z011.datum960.translatedRoot Elkies28.K28Z011.datum961.translatedRoot
    Elkies28.K28Z011.datum959.exponent Elkies28.K28Z011.datum960.exponent Elkies28.K28Z011.datum961.exponent
    Elkies28.K28Z011.datum959.root Elkies28.K28Z011.datum960.root Elkies28.K28Z011.datum961.root
    59376 59377 59378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum959 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum959 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum959 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum960 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum960 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum960 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum961 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum961 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum961 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143529) =
      [(59376, 2), (59377, 2), (59378, 2)])

/-- Fully split scalar CSR row 143530, above 741031. -/
theorem row_143530 : ordinaryPi (FullData.A.row (143530 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 741031) := ⟨Elkies28.K28Z011.datum969.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143530 : Fin 149155) 741031
    Elkies28.K28Z011.datum969.translatedRoot Elkies28.K28Z011.datum970.translatedRoot Elkies28.K28Z011.datum971.translatedRoot
    Elkies28.K28Z011.datum969.exponent Elkies28.K28Z011.datum970.exponent Elkies28.K28Z011.datum971.exponent
    Elkies28.K28Z011.datum969.root Elkies28.K28Z011.datum970.root Elkies28.K28Z011.datum971.root
    59386 59387 59388
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum969 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum969 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum969 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum970 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum970 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum970 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum971 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum971 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum971 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59388, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143530) =
      [(59386, 2), (59387, 2), (59388, 2)])

/-- Fully split scalar CSR row 143531, above 741101. -/
theorem row_143531 : ordinaryPi (FullData.A.row (143531 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 741101) := ⟨Elkies28.K28Z011.datum975.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143531 : Fin 149155) 741101
    Elkies28.K28Z011.datum975.translatedRoot Elkies28.K28Z011.datum976.translatedRoot Elkies28.K28Z011.datum977.translatedRoot
    Elkies28.K28Z011.datum975.exponent Elkies28.K28Z011.datum976.exponent Elkies28.K28Z011.datum977.exponent
    Elkies28.K28Z011.datum975.root Elkies28.K28Z011.datum976.root Elkies28.K28Z011.datum977.root
    59392 59393 59394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum975 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum975 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum975 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum976 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum976 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum976 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum977 ∈ Elkies28.K28C296.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum977 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum977 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143531) =
      [(59392, 2), (59393, 2), (59394, 2)])

/-- Fully split scalar CSR row 143532, above 741229. -/
theorem row_143532 : ordinaryPi (FullData.A.row (143532 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 741229) := ⟨Elkies28.K28Z011.datum984.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143532 : Fin 149155) 741229
    Elkies28.K28Z011.datum984.translatedRoot Elkies28.K28Z011.datum985.translatedRoot Elkies28.K28Z011.datum986.translatedRoot
    Elkies28.K28Z011.datum984.exponent Elkies28.K28Z011.datum985.exponent Elkies28.K28Z011.datum986.exponent
    Elkies28.K28Z011.datum984.root Elkies28.K28Z011.datum985.root Elkies28.K28Z011.datum986.root
    59401 59402 59403
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum984 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum984 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum984 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum985 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum985 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum985 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum986 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum986 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum986 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59403, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143532) =
      [(59401, 2), (59402, 2), (59403, 2)])

/-- Fully split scalar CSR row 143533, above 741337. -/
theorem row_143533 : ordinaryPi (FullData.A.row (143533 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 741337) := ⟨Elkies28.K28Z011.datum989.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143533 : Fin 149155) 741337
    Elkies28.K28Z011.datum989.translatedRoot Elkies28.K28Z011.datum990.translatedRoot Elkies28.K28Z011.datum991.translatedRoot
    Elkies28.K28Z011.datum989.exponent Elkies28.K28Z011.datum990.exponent Elkies28.K28Z011.datum991.exponent
    Elkies28.K28Z011.datum989.root Elkies28.K28Z011.datum990.root Elkies28.K28Z011.datum991.root
    59406 59407 59408
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum989 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum989 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum989 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum990 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum990 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum990 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum991 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum991 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum991 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59408, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143533) =
      [(59406, 2), (59407, 2), (59408, 2)])

/-- Fully split scalar CSR row 143534, above 741457. -/
theorem row_143534 : ordinaryPi (FullData.A.row (143534 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 741457) := ⟨Elkies28.K28Z011.datum998.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143534 : Fin 149155) 741457
    Elkies28.K28Z011.datum998.translatedRoot Elkies28.K28Z011.datum999.translatedRoot Elkies28.K28Z012.datum000.translatedRoot
    Elkies28.K28Z011.datum998.exponent Elkies28.K28Z011.datum999.exponent Elkies28.K28Z012.datum000.exponent
    Elkies28.K28Z011.datum998.root Elkies28.K28Z011.datum999.root Elkies28.K28Z012.datum000.root
    59415 59416 59417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum998 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum998 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum998 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum999 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum999 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum999 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum000 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum000 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum000 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143534) =
      [(59415, 2), (59416, 2), (59417, 2)])

/-- Fully split scalar CSR row 143535, above 741467. -/
theorem row_143535 : ordinaryPi (FullData.A.row (143535 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 741467) := ⟨Elkies28.K28Z012.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143535 : Fin 149155) 741467
    Elkies28.K28Z012.datum001.translatedRoot Elkies28.K28Z012.datum002.translatedRoot Elkies28.K28Z012.datum003.translatedRoot
    Elkies28.K28Z012.datum001.exponent Elkies28.K28Z012.datum002.exponent Elkies28.K28Z012.datum003.exponent
    Elkies28.K28Z012.datum001.root Elkies28.K28Z012.datum002.root Elkies28.K28Z012.datum003.root
    59418 59419 59420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum001 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum001 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum001 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum002 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum002 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum002 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum003 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum003 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum003 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143535) =
      [(59418, 2), (59419, 2), (59420, 2)])

/-- Fully split scalar CSR row 143536, above 741509. -/
theorem row_143536 : ordinaryPi (FullData.A.row (143536 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 741509) := ⟨Elkies28.K28Z012.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143536 : Fin 149155) 741509
    Elkies28.K28Z012.datum007.translatedRoot Elkies28.K28Z012.datum008.translatedRoot Elkies28.K28Z012.datum009.translatedRoot
    Elkies28.K28Z012.datum007.exponent Elkies28.K28Z012.datum008.exponent Elkies28.K28Z012.datum009.exponent
    Elkies28.K28Z012.datum007.root Elkies28.K28Z012.datum008.root Elkies28.K28Z012.datum009.root
    59424 59425 59426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum007 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum007 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum007 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum008 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum008 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum008 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum009 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum009 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum009 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143536) =
      [(59424, 2), (59425, 2), (59426, 2)])

/-- Fully split scalar CSR row 143537, above 741569. -/
theorem row_143537 : ordinaryPi (FullData.A.row (143537 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 741569) := ⟨Elkies28.K28Z012.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143537 : Fin 149155) 741569
    Elkies28.K28Z012.datum010.translatedRoot Elkies28.K28Z012.datum011.translatedRoot Elkies28.K28Z012.datum012.translatedRoot
    Elkies28.K28Z012.datum010.exponent Elkies28.K28Z012.datum011.exponent Elkies28.K28Z012.datum012.exponent
    Elkies28.K28Z012.datum010.root Elkies28.K28Z012.datum011.root Elkies28.K28Z012.datum012.root
    59427 59428 59429
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum010 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum010 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum010 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum011 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum011 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum011 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum012 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum012 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum012 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59429, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143537) =
      [(59427, 2), (59428, 2), (59429, 2)])

/-- Fully split scalar CSR row 143538, above 741599. -/
theorem row_143538 : ordinaryPi (FullData.A.row (143538 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 741599) := ⟨Elkies28.K28Z012.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143538 : Fin 149155) 741599
    Elkies28.K28Z012.datum013.translatedRoot Elkies28.K28Z012.datum014.translatedRoot Elkies28.K28Z012.datum015.translatedRoot
    Elkies28.K28Z012.datum013.exponent Elkies28.K28Z012.datum014.exponent Elkies28.K28Z012.datum015.exponent
    Elkies28.K28Z012.datum013.root Elkies28.K28Z012.datum014.root Elkies28.K28Z012.datum015.root
    59430 59431 59432
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum013 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum013 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum013 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum014 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum014 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum014 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum015 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum015 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum015 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59432, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143538) =
      [(59430, 2), (59431, 2), (59432, 2)])

/-- Fully split scalar CSR row 143539, above 741683. -/
theorem row_143539 : ordinaryPi (FullData.A.row (143539 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 741683) := ⟨Elkies28.K28Z012.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143539 : Fin 149155) 741683
    Elkies28.K28Z012.datum019.translatedRoot Elkies28.K28Z012.datum020.translatedRoot Elkies28.K28Z012.datum021.translatedRoot
    Elkies28.K28Z012.datum019.exponent Elkies28.K28Z012.datum020.exponent Elkies28.K28Z012.datum021.exponent
    Elkies28.K28Z012.datum019.root Elkies28.K28Z012.datum020.root Elkies28.K28Z012.datum021.root
    59436 59437 59438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum019 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum019 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum019 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum020 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum020 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum020 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum021 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum021 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum021 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143539) =
      [(59436, 2), (59437, 2), (59438, 2)])

/-- Fully split scalar CSR row 143540, above 741721. -/
theorem row_143540 : ordinaryPi (FullData.A.row (143540 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 741721) := ⟨Elkies28.K28Z012.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143540 : Fin 149155) 741721
    Elkies28.K28Z012.datum024.translatedRoot Elkies28.K28Z012.datum025.translatedRoot Elkies28.K28Z012.datum026.translatedRoot
    Elkies28.K28Z012.datum024.exponent Elkies28.K28Z012.datum025.exponent Elkies28.K28Z012.datum026.exponent
    Elkies28.K28Z012.datum024.root Elkies28.K28Z012.datum025.root Elkies28.K28Z012.datum026.root
    59441 59442 59443
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum024 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum024 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum024 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum025 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum025 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum025 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum026 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum026 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum026 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59443, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143540) =
      [(59441, 2), (59442, 2), (59443, 2)])

/-- Fully split scalar CSR row 143541, above 741827. -/
theorem row_143541 : ordinaryPi (FullData.A.row (143541 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 741827) := ⟨Elkies28.K28Z012.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143541 : Fin 149155) 741827
    Elkies28.K28Z012.datum029.translatedRoot Elkies28.K28Z012.datum030.translatedRoot Elkies28.K28Z012.datum031.translatedRoot
    Elkies28.K28Z012.datum029.exponent Elkies28.K28Z012.datum030.exponent Elkies28.K28Z012.datum031.exponent
    Elkies28.K28Z012.datum029.root Elkies28.K28Z012.datum030.root Elkies28.K28Z012.datum031.root
    59446 59447 59448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum029 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum029 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum029 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum030 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum030 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum030 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum031 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum031 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum031 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143541) =
      [(59446, 2), (59447, 2), (59448, 2)])

/-- Fully split scalar CSR row 143542, above 741857. -/
theorem row_143542 : ordinaryPi (FullData.A.row (143542 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 741857) := ⟨Elkies28.K28Z012.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143542 : Fin 149155) 741857
    Elkies28.K28Z012.datum033.translatedRoot Elkies28.K28Z012.datum034.translatedRoot Elkies28.K28Z012.datum035.translatedRoot
    Elkies28.K28Z012.datum033.exponent Elkies28.K28Z012.datum034.exponent Elkies28.K28Z012.datum035.exponent
    Elkies28.K28Z012.datum033.root Elkies28.K28Z012.datum034.root Elkies28.K28Z012.datum035.root
    59450 59451 59452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum033 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum033 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum033 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum034 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum034 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum034 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum035 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum035 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum035 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143542) =
      [(59450, 2), (59451, 2), (59452, 2)])

/-- Fully split scalar CSR row 143543, above 741869. -/
theorem row_143543 : ordinaryPi (FullData.A.row (143543 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 741869) := ⟨Elkies28.K28Z012.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143543 : Fin 149155) 741869
    Elkies28.K28Z012.datum037.translatedRoot Elkies28.K28Z012.datum038.translatedRoot Elkies28.K28Z012.datum039.translatedRoot
    Elkies28.K28Z012.datum037.exponent Elkies28.K28Z012.datum038.exponent Elkies28.K28Z012.datum039.exponent
    Elkies28.K28Z012.datum037.root Elkies28.K28Z012.datum038.root Elkies28.K28Z012.datum039.root
    59454 59455 59456
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum037 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum037 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum037 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum038 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum038 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum038 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum039 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum039 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum039 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59456, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143543) =
      [(59454, 2), (59455, 2), (59456, 2)])

/-- Fully split scalar CSR row 143544, above 741929. -/
theorem row_143544 : ordinaryPi (FullData.A.row (143544 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 741929) := ⟨Elkies28.K28Z012.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143544 : Fin 149155) 741929
    Elkies28.K28Z012.datum041.translatedRoot Elkies28.K28Z012.datum042.translatedRoot Elkies28.K28Z012.datum043.translatedRoot
    Elkies28.K28Z012.datum041.exponent Elkies28.K28Z012.datum042.exponent Elkies28.K28Z012.datum043.exponent
    Elkies28.K28Z012.datum041.root Elkies28.K28Z012.datum042.root Elkies28.K28Z012.datum043.root
    59458 59459 59460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum041 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum041 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum041 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum042 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum042 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum042 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum043 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum043 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum043 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143544) =
      [(59458, 2), (59459, 2), (59460, 2)])

/-- Fully split scalar CSR row 143545, above 742117. -/
theorem row_143545 : ordinaryPi (FullData.A.row (143545 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 742117) := ⟨Elkies28.K28Z012.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143545 : Fin 149155) 742117
    Elkies28.K28Z012.datum051.translatedRoot Elkies28.K28Z012.datum052.translatedRoot Elkies28.K28Z012.datum053.translatedRoot
    Elkies28.K28Z012.datum051.exponent Elkies28.K28Z012.datum052.exponent Elkies28.K28Z012.datum053.exponent
    Elkies28.K28Z012.datum051.root Elkies28.K28Z012.datum052.root Elkies28.K28Z012.datum053.root
    59468 59469 59470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum051 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum051 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum051 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum052 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum052 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum052 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum053 ∈ Elkies28.K28C297.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum053 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum053 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143545) =
      [(59468, 2), (59469, 2), (59470, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
