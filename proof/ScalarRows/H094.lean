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
/-- Fully split scalar CSR row 143046, above 701377. -/
theorem row_143046 : ordinaryPi (FullData.A.row (143046 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 701377) := ⟨Elkies28.K28Z009.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143046 : Fin 149155) 701377
    Elkies28.K28Z009.datum040.translatedRoot Elkies28.K28Z009.datum041.translatedRoot Elkies28.K28Z009.datum042.translatedRoot
    Elkies28.K28Z009.datum040.exponent Elkies28.K28Z009.datum041.exponent Elkies28.K28Z009.datum042.exponent
    Elkies28.K28Z009.datum040.root Elkies28.K28Z009.datum041.root Elkies28.K28Z009.datum042.root
    56457 56458 56459
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum040 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum040 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum040 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum041 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum041 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum041 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum042 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum042 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum042 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56459, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143046) =
      [(56457, 2), (56458, 2), (56459, 2)])

/-- Fully split scalar CSR row 143047, above 701383. -/
theorem row_143047 : ordinaryPi (FullData.A.row (143047 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 701383) := ⟨Elkies28.K28Z009.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143047 : Fin 149155) 701383
    Elkies28.K28Z009.datum043.translatedRoot Elkies28.K28Z009.datum044.translatedRoot Elkies28.K28Z009.datum045.translatedRoot
    Elkies28.K28Z009.datum043.exponent Elkies28.K28Z009.datum044.exponent Elkies28.K28Z009.datum045.exponent
    Elkies28.K28Z009.datum043.root Elkies28.K28Z009.datum044.root Elkies28.K28Z009.datum045.root
    56460 56461 56462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum043 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum043 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum043 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum044 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum044 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum044 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum045 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum045 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum045 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143047) =
      [(56460, 2), (56461, 2), (56462, 2)])

/-- Fully split scalar CSR row 143048, above 701399. -/
theorem row_143048 : ordinaryPi (FullData.A.row (143048 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 701399) := ⟨Elkies28.K28Z009.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143048 : Fin 149155) 701399
    Elkies28.K28Z009.datum046.translatedRoot Elkies28.K28Z009.datum047.translatedRoot Elkies28.K28Z009.datum048.translatedRoot
    Elkies28.K28Z009.datum046.exponent Elkies28.K28Z009.datum047.exponent Elkies28.K28Z009.datum048.exponent
    Elkies28.K28Z009.datum046.root Elkies28.K28Z009.datum047.root Elkies28.K28Z009.datum048.root
    56463 56464 56465
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum046 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum046 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum046 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum047 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum047 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum047 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum048 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum048 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum048 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56465, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143048) =
      [(56463, 2), (56464, 2), (56465, 2)])

/-- Fully split scalar CSR row 143049, above 701507. -/
theorem row_143049 : ordinaryPi (FullData.A.row (143049 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 701507) := ⟨Elkies28.K28Z009.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143049 : Fin 149155) 701507
    Elkies28.K28Z009.datum057.translatedRoot Elkies28.K28Z009.datum058.translatedRoot Elkies28.K28Z009.datum059.translatedRoot
    Elkies28.K28Z009.datum057.exponent Elkies28.K28Z009.datum058.exponent Elkies28.K28Z009.datum059.exponent
    Elkies28.K28Z009.datum057.root Elkies28.K28Z009.datum058.root Elkies28.K28Z009.datum059.root
    56474 56475 56476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum057 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum057 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum057 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum058 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum058 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum058 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum059 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum059 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum059 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143049) =
      [(56474, 2), (56475, 2), (56476, 2)])

/-- Fully split scalar CSR row 143050, above 701627. -/
theorem row_143050 : ordinaryPi (FullData.A.row (143050 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 701627) := ⟨Elkies28.K28Z009.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143050 : Fin 149155) 701627
    Elkies28.K28Z009.datum065.translatedRoot Elkies28.K28Z009.datum066.translatedRoot Elkies28.K28Z009.datum067.translatedRoot
    Elkies28.K28Z009.datum065.exponent Elkies28.K28Z009.datum066.exponent Elkies28.K28Z009.datum067.exponent
    Elkies28.K28Z009.datum065.root Elkies28.K28Z009.datum066.root Elkies28.K28Z009.datum067.root
    56482 56483 56484
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum065 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum065 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum065 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum066 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum066 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum066 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum067 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum067 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum067 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56484, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143050) =
      [(56482, 2), (56483, 2), (56484, 2)])

/-- Fully split scalar CSR row 143051, above 701653. -/
theorem row_143051 : ordinaryPi (FullData.A.row (143051 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 701653) := ⟨Elkies28.K28Z009.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143051 : Fin 149155) 701653
    Elkies28.K28Z009.datum069.translatedRoot Elkies28.K28Z009.datum070.translatedRoot Elkies28.K28Z009.datum071.translatedRoot
    Elkies28.K28Z009.datum069.exponent Elkies28.K28Z009.datum070.exponent Elkies28.K28Z009.datum071.exponent
    Elkies28.K28Z009.datum069.root Elkies28.K28Z009.datum070.root Elkies28.K28Z009.datum071.root
    56486 56487 56488
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum069 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum069 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum069 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum070 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum070 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum070 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum071 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum071 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum071 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56488, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143051) =
      [(56486, 2), (56487, 2), (56488, 2)])

/-- Fully split scalar CSR row 143052, above 701719. -/
theorem row_143052 : ordinaryPi (FullData.A.row (143052 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 701719) := ⟨Elkies28.K28Z009.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143052 : Fin 149155) 701719
    Elkies28.K28Z009.datum075.translatedRoot Elkies28.K28Z009.datum076.translatedRoot Elkies28.K28Z009.datum077.translatedRoot
    Elkies28.K28Z009.datum075.exponent Elkies28.K28Z009.datum076.exponent Elkies28.K28Z009.datum077.exponent
    Elkies28.K28Z009.datum075.root Elkies28.K28Z009.datum076.root Elkies28.K28Z009.datum077.root
    56492 56493 56494
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum075 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum075 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum075 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum076 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum076 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum076 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum077 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum077 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum077 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56494, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143052) =
      [(56492, 2), (56493, 2), (56494, 2)])

/-- Fully split scalar CSR row 143053, above 701791. -/
theorem row_143053 : ordinaryPi (FullData.A.row (143053 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 701791) := ⟨Elkies28.K28Z009.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143053 : Fin 149155) 701791
    Elkies28.K28Z009.datum081.translatedRoot Elkies28.K28Z009.datum082.translatedRoot Elkies28.K28Z009.datum083.translatedRoot
    Elkies28.K28Z009.datum081.exponent Elkies28.K28Z009.datum082.exponent Elkies28.K28Z009.datum083.exponent
    Elkies28.K28Z009.datum081.root Elkies28.K28Z009.datum082.root Elkies28.K28Z009.datum083.root
    56498 56499 56500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum081 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum081 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum081 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum082 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum082 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum082 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum083 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum083 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum083 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143053) =
      [(56498, 2), (56499, 2), (56500, 2)])

/-- Fully split scalar CSR row 143054, above 701957. -/
theorem row_143054 : ordinaryPi (FullData.A.row (143054 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 701957) := ⟨Elkies28.K28Z009.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143054 : Fin 149155) 701957
    Elkies28.K28Z009.datum088.translatedRoot Elkies28.K28Z009.datum089.translatedRoot Elkies28.K28Z009.datum090.translatedRoot
    Elkies28.K28Z009.datum088.exponent Elkies28.K28Z009.datum089.exponent Elkies28.K28Z009.datum090.exponent
    Elkies28.K28Z009.datum088.root Elkies28.K28Z009.datum089.root Elkies28.K28Z009.datum090.root
    56505 56506 56507
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum088 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum088 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum088 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum089 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum089 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum089 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum090 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum090 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum090 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56507, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143054) =
      [(56505, 2), (56506, 2), (56507, 2)])

/-- Fully split scalar CSR row 143055, above 702139. -/
theorem row_143055 : ordinaryPi (FullData.A.row (143055 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 702139) := ⟨Elkies28.K28Z009.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143055 : Fin 149155) 702139
    Elkies28.K28Z009.datum099.translatedRoot Elkies28.K28Z009.datum100.translatedRoot Elkies28.K28Z009.datum101.translatedRoot
    Elkies28.K28Z009.datum099.exponent Elkies28.K28Z009.datum100.exponent Elkies28.K28Z009.datum101.exponent
    Elkies28.K28Z009.datum099.root Elkies28.K28Z009.datum100.root Elkies28.K28Z009.datum101.root
    56516 56517 56518
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum099 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum099 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum099 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum100 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum100 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum100 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum101 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum101 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum101 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56518, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143055) =
      [(56516, 2), (56517, 2), (56518, 2)])

/-- Fully split scalar CSR row 143056, above 702179. -/
theorem row_143056 : ordinaryPi (FullData.A.row (143056 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 702179) := ⟨Elkies28.K28Z009.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143056 : Fin 149155) 702179
    Elkies28.K28Z009.datum102.translatedRoot Elkies28.K28Z009.datum103.translatedRoot Elkies28.K28Z009.datum104.translatedRoot
    Elkies28.K28Z009.datum102.exponent Elkies28.K28Z009.datum103.exponent Elkies28.K28Z009.datum104.exponent
    Elkies28.K28Z009.datum102.root Elkies28.K28Z009.datum103.root Elkies28.K28Z009.datum104.root
    56519 56520 56521
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum102 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum102 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum102 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum103 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum103 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum103 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum104 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum104 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum104 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56521, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143056) =
      [(56519, 2), (56520, 2), (56521, 2)])

/-- Fully split scalar CSR row 143057, above 702193. -/
theorem row_143057 : ordinaryPi (FullData.A.row (143057 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 702193) := ⟨Elkies28.K28Z009.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143057 : Fin 149155) 702193
    Elkies28.K28Z009.datum105.translatedRoot Elkies28.K28Z009.datum106.translatedRoot Elkies28.K28Z009.datum107.translatedRoot
    Elkies28.K28Z009.datum105.exponent Elkies28.K28Z009.datum106.exponent Elkies28.K28Z009.datum107.exponent
    Elkies28.K28Z009.datum105.root Elkies28.K28Z009.datum106.root Elkies28.K28Z009.datum107.root
    56522 56523 56524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum105 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum105 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum105 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum106 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum106 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum106 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum107 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum107 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum107 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143057) =
      [(56522, 2), (56523, 2), (56524, 2)])

/-- Fully split scalar CSR row 143058, above 702199. -/
theorem row_143058 : ordinaryPi (FullData.A.row (143058 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 702199) := ⟨Elkies28.K28Z009.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143058 : Fin 149155) 702199
    Elkies28.K28Z009.datum108.translatedRoot Elkies28.K28Z009.datum109.translatedRoot Elkies28.K28Z009.datum110.translatedRoot
    Elkies28.K28Z009.datum108.exponent Elkies28.K28Z009.datum109.exponent Elkies28.K28Z009.datum110.exponent
    Elkies28.K28Z009.datum108.root Elkies28.K28Z009.datum109.root Elkies28.K28Z009.datum110.root
    56525 56526 56527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum108 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum108 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum108 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum109 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum109 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum109 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum110 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum110 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum110 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143058) =
      [(56525, 2), (56526, 2), (56527, 2)])

/-- Fully split scalar CSR row 143059, above 702283. -/
theorem row_143059 : ordinaryPi (FullData.A.row (143059 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 702283) := ⟨Elkies28.K28Z009.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143059 : Fin 149155) 702283
    Elkies28.K28Z009.datum113.translatedRoot Elkies28.K28Z009.datum114.translatedRoot Elkies28.K28Z009.datum115.translatedRoot
    Elkies28.K28Z009.datum113.exponent Elkies28.K28Z009.datum114.exponent Elkies28.K28Z009.datum115.exponent
    Elkies28.K28Z009.datum113.root Elkies28.K28Z009.datum114.root Elkies28.K28Z009.datum115.root
    56530 56531 56532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum113 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum113 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum113 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum114 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum114 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum114 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum115 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum115 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum115 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143059) =
      [(56530, 2), (56531, 2), (56532, 2)])

/-- Fully split scalar CSR row 143060, above 702341. -/
theorem row_143060 : ordinaryPi (FullData.A.row (143060 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 702341) := ⟨Elkies28.K28Z009.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143060 : Fin 149155) 702341
    Elkies28.K28Z009.datum118.translatedRoot Elkies28.K28Z009.datum119.translatedRoot Elkies28.K28Z009.datum120.translatedRoot
    Elkies28.K28Z009.datum118.exponent Elkies28.K28Z009.datum119.exponent Elkies28.K28Z009.datum120.exponent
    Elkies28.K28Z009.datum118.root Elkies28.K28Z009.datum119.root Elkies28.K28Z009.datum120.root
    56535 56536 56537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum118 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum118 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum118 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum119 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum119 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum119 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum120 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum120 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum120 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143060) =
      [(56535, 2), (56536, 2), (56537, 2)])

/-- Fully split scalar CSR row 143061, above 702379. -/
theorem row_143061 : ordinaryPi (FullData.A.row (143061 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 702379) := ⟨Elkies28.K28Z009.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143061 : Fin 149155) 702379
    Elkies28.K28Z009.datum124.translatedRoot Elkies28.K28Z009.datum125.translatedRoot Elkies28.K28Z009.datum126.translatedRoot
    Elkies28.K28Z009.datum124.exponent Elkies28.K28Z009.datum125.exponent Elkies28.K28Z009.datum126.exponent
    Elkies28.K28Z009.datum124.root Elkies28.K28Z009.datum125.root Elkies28.K28Z009.datum126.root
    56541 56542 56543
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum124 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum124 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum124 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum125 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum125 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum125 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum126 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum126 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum126 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56543, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143061) =
      [(56541, 2), (56542, 2), (56543, 2)])

/-- Fully split scalar CSR row 143062, above 702557. -/
theorem row_143062 : ordinaryPi (FullData.A.row (143062 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 702557) := ⟨Elkies28.K28Z009.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143062 : Fin 149155) 702557
    Elkies28.K28Z009.datum140.translatedRoot Elkies28.K28Z009.datum141.translatedRoot Elkies28.K28Z009.datum142.translatedRoot
    Elkies28.K28Z009.datum140.exponent Elkies28.K28Z009.datum141.exponent Elkies28.K28Z009.datum142.exponent
    Elkies28.K28Z009.datum140.root Elkies28.K28Z009.datum141.root Elkies28.K28Z009.datum142.root
    56557 56558 56559
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum140 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum140 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum140 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum141 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum141 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum141 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum142 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum142 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum142 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56559, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143062) =
      [(56557, 2), (56558, 2), (56559, 2)])

/-- Fully split scalar CSR row 143063, above 702607. -/
theorem row_143063 : ordinaryPi (FullData.A.row (143063 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 702607) := ⟨Elkies28.K28Z009.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143063 : Fin 149155) 702607
    Elkies28.K28Z009.datum146.translatedRoot Elkies28.K28Z009.datum147.translatedRoot Elkies28.K28Z009.datum148.translatedRoot
    Elkies28.K28Z009.datum146.exponent Elkies28.K28Z009.datum147.exponent Elkies28.K28Z009.datum148.exponent
    Elkies28.K28Z009.datum146.root Elkies28.K28Z009.datum147.root Elkies28.K28Z009.datum148.root
    56563 56564 56565
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum146 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum146 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum146 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum147 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum147 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum147 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum148 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum148 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum148 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56565, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143063) =
      [(56563, 2), (56564, 2), (56565, 2)])

/-- Fully split scalar CSR row 143064, above 702731. -/
theorem row_143064 : ordinaryPi (FullData.A.row (143064 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 702731) := ⟨Elkies28.K28Z009.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143064 : Fin 149155) 702731
    Elkies28.K28Z009.datum152.translatedRoot Elkies28.K28Z009.datum153.translatedRoot Elkies28.K28Z009.datum154.translatedRoot
    Elkies28.K28Z009.datum152.exponent Elkies28.K28Z009.datum153.exponent Elkies28.K28Z009.datum154.exponent
    Elkies28.K28Z009.datum152.root Elkies28.K28Z009.datum153.root Elkies28.K28Z009.datum154.root
    56569 56570 56571
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum152 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum152 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum152 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum153 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum153 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum153 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum154 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum154 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum154 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56571, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143064) =
      [(56569, 2), (56570, 2), (56571, 2)])

/-- Fully split scalar CSR row 143065, above 702743. -/
theorem row_143065 : ordinaryPi (FullData.A.row (143065 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 702743) := ⟨Elkies28.K28Z009.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143065 : Fin 149155) 702743
    Elkies28.K28Z009.datum156.translatedRoot Elkies28.K28Z009.datum157.translatedRoot Elkies28.K28Z009.datum158.translatedRoot
    Elkies28.K28Z009.datum156.exponent Elkies28.K28Z009.datum157.exponent Elkies28.K28Z009.datum158.exponent
    Elkies28.K28Z009.datum156.root Elkies28.K28Z009.datum157.root Elkies28.K28Z009.datum158.root
    56573 56574 56575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum156 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum156 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum156 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum157 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum157 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum157 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum158 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum158 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum158 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143065) =
      [(56573, 2), (56574, 2), (56575, 2)])

/-- Fully split scalar CSR row 143066, above 702887. -/
theorem row_143066 : ordinaryPi (FullData.A.row (143066 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 702887) := ⟨Elkies28.K28Z009.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143066 : Fin 149155) 702887
    Elkies28.K28Z009.datum162.translatedRoot Elkies28.K28Z009.datum163.translatedRoot Elkies28.K28Z009.datum164.translatedRoot
    Elkies28.K28Z009.datum162.exponent Elkies28.K28Z009.datum163.exponent Elkies28.K28Z009.datum164.exponent
    Elkies28.K28Z009.datum162.root Elkies28.K28Z009.datum163.root Elkies28.K28Z009.datum164.root
    56579 56580 56581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum162 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum162 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum162 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum163 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum163 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum163 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum164 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum164 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum164 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143066) =
      [(56579, 2), (56580, 2), (56581, 2)])

/-- Fully split scalar CSR row 143067, above 702913. -/
theorem row_143067 : ordinaryPi (FullData.A.row (143067 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 702913) := ⟨Elkies28.K28Z009.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143067 : Fin 149155) 702913
    Elkies28.K28Z009.datum165.translatedRoot Elkies28.K28Z009.datum166.translatedRoot Elkies28.K28Z009.datum167.translatedRoot
    Elkies28.K28Z009.datum165.exponent Elkies28.K28Z009.datum166.exponent Elkies28.K28Z009.datum167.exponent
    Elkies28.K28Z009.datum165.root Elkies28.K28Z009.datum166.root Elkies28.K28Z009.datum167.root
    56582 56583 56584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum165 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum165 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum165 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum166 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum166 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum166 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum167 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum167 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum167 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143067) =
      [(56582, 2), (56583, 2), (56584, 2)])

/-- Fully split scalar CSR row 143068, above 703127. -/
theorem row_143068 : ordinaryPi (FullData.A.row (143068 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 703127) := ⟨Elkies28.K28Z009.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143068 : Fin 149155) 703127
    Elkies28.K28Z009.datum176.translatedRoot Elkies28.K28Z009.datum177.translatedRoot Elkies28.K28Z009.datum178.translatedRoot
    Elkies28.K28Z009.datum176.exponent Elkies28.K28Z009.datum177.exponent Elkies28.K28Z009.datum178.exponent
    Elkies28.K28Z009.datum176.root Elkies28.K28Z009.datum177.root Elkies28.K28Z009.datum178.root
    56593 56594 56595
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum176 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum176 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum176 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum177 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum177 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum177 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum178 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum178 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum178 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56595, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143068) =
      [(56593, 2), (56594, 2), (56595, 2)])

/-- Fully split scalar CSR row 143069, above 703193. -/
theorem row_143069 : ordinaryPi (FullData.A.row (143069 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 703193) := ⟨Elkies28.K28Z009.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143069 : Fin 149155) 703193
    Elkies28.K28Z009.datum179.translatedRoot Elkies28.K28Z009.datum180.translatedRoot Elkies28.K28Z009.datum181.translatedRoot
    Elkies28.K28Z009.datum179.exponent Elkies28.K28Z009.datum180.exponent Elkies28.K28Z009.datum181.exponent
    Elkies28.K28Z009.datum179.root Elkies28.K28Z009.datum180.root Elkies28.K28Z009.datum181.root
    56596 56597 56598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum179 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum179 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum179 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum180 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum180 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum180 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum181 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum181 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum181 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143069) =
      [(56596, 2), (56597, 2), (56598, 2)])

/-- Fully split scalar CSR row 143070, above 703211. -/
theorem row_143070 : ordinaryPi (FullData.A.row (143070 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 703211) := ⟨Elkies28.K28Z009.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143070 : Fin 149155) 703211
    Elkies28.K28Z009.datum182.translatedRoot Elkies28.K28Z009.datum183.translatedRoot Elkies28.K28Z009.datum184.translatedRoot
    Elkies28.K28Z009.datum182.exponent Elkies28.K28Z009.datum183.exponent Elkies28.K28Z009.datum184.exponent
    Elkies28.K28Z009.datum182.root Elkies28.K28Z009.datum183.root Elkies28.K28Z009.datum184.root
    56599 56600 56601
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum182 ∈ Elkies28.K28C282.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum182 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum182 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum183 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum183 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum183 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum184 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum184 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum184 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56601, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143070) =
      [(56599, 2), (56600, 2), (56601, 2)])

/-- Fully split scalar CSR row 143071, above 703357. -/
theorem row_143071 : ordinaryPi (FullData.A.row (143071 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 703357) := ⟨Elkies28.K28Z009.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143071 : Fin 149155) 703357
    Elkies28.K28Z009.datum192.translatedRoot Elkies28.K28Z009.datum193.translatedRoot Elkies28.K28Z009.datum194.translatedRoot
    Elkies28.K28Z009.datum192.exponent Elkies28.K28Z009.datum193.exponent Elkies28.K28Z009.datum194.exponent
    Elkies28.K28Z009.datum192.root Elkies28.K28Z009.datum193.root Elkies28.K28Z009.datum194.root
    56609 56610 56611
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum192 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum192 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum192 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum193 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum193 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum193 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum194 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum194 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum194 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56611, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143071) =
      [(56609, 2), (56610, 2), (56611, 2)])

/-- Fully split scalar CSR row 143072, above 703379. -/
theorem row_143072 : ordinaryPi (FullData.A.row (143072 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 703379) := ⟨Elkies28.K28Z009.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143072 : Fin 149155) 703379
    Elkies28.K28Z009.datum195.translatedRoot Elkies28.K28Z009.datum196.translatedRoot Elkies28.K28Z009.datum197.translatedRoot
    Elkies28.K28Z009.datum195.exponent Elkies28.K28Z009.datum196.exponent Elkies28.K28Z009.datum197.exponent
    Elkies28.K28Z009.datum195.root Elkies28.K28Z009.datum196.root Elkies28.K28Z009.datum197.root
    56612 56613 56614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum195 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum195 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum195 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum196 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum196 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum196 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum197 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum197 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum197 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143072) =
      [(56612, 2), (56613, 2), (56614, 2)])

/-- Fully split scalar CSR row 143073, above 703559. -/
theorem row_143073 : ordinaryPi (FullData.A.row (143073 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 703559) := ⟨Elkies28.K28Z009.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143073 : Fin 149155) 703559
    Elkies28.K28Z009.datum207.translatedRoot Elkies28.K28Z009.datum208.translatedRoot Elkies28.K28Z009.datum209.translatedRoot
    Elkies28.K28Z009.datum207.exponent Elkies28.K28Z009.datum208.exponent Elkies28.K28Z009.datum209.exponent
    Elkies28.K28Z009.datum207.root Elkies28.K28Z009.datum208.root Elkies28.K28Z009.datum209.root
    56624 56625 56626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum207 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum207 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum207 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum208 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum208 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum208 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum209 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum209 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum209 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143073) =
      [(56624, 2), (56625, 2), (56626, 2)])

/-- Fully split scalar CSR row 143074, above 703789. -/
theorem row_143074 : ordinaryPi (FullData.A.row (143074 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 703789) := ⟨Elkies28.K28Z009.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143074 : Fin 149155) 703789
    Elkies28.K28Z009.datum219.translatedRoot Elkies28.K28Z009.datum220.translatedRoot Elkies28.K28Z009.datum221.translatedRoot
    Elkies28.K28Z009.datum219.exponent Elkies28.K28Z009.datum220.exponent Elkies28.K28Z009.datum221.exponent
    Elkies28.K28Z009.datum219.root Elkies28.K28Z009.datum220.root Elkies28.K28Z009.datum221.root
    56636 56637 56638
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum219 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum219 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum219 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum220 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum220 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum220 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum221 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum221 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum221 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56638, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143074) =
      [(56636, 2), (56637, 2), (56638, 2)])

/-- Fully split scalar CSR row 143075, above 703903. -/
theorem row_143075 : ordinaryPi (FullData.A.row (143075 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 703903) := ⟨Elkies28.K28Z009.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143075 : Fin 149155) 703903
    Elkies28.K28Z009.datum227.translatedRoot Elkies28.K28Z009.datum228.translatedRoot Elkies28.K28Z009.datum229.translatedRoot
    Elkies28.K28Z009.datum227.exponent Elkies28.K28Z009.datum228.exponent Elkies28.K28Z009.datum229.exponent
    Elkies28.K28Z009.datum227.root Elkies28.K28Z009.datum228.root Elkies28.K28Z009.datum229.root
    56644 56645 56646
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum227 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum227 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum227 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum228 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum228 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum228 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum229 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum229 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum229 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56646, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143075) =
      [(56644, 2), (56645, 2), (56646, 2)])

/-- Fully split scalar CSR row 143076, above 704017. -/
theorem row_143076 : ordinaryPi (FullData.A.row (143076 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 704017) := ⟨Elkies28.K28Z009.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143076 : Fin 149155) 704017
    Elkies28.K28Z009.datum235.translatedRoot Elkies28.K28Z009.datum236.translatedRoot Elkies28.K28Z009.datum237.translatedRoot
    Elkies28.K28Z009.datum235.exponent Elkies28.K28Z009.datum236.exponent Elkies28.K28Z009.datum237.exponent
    Elkies28.K28Z009.datum235.root Elkies28.K28Z009.datum236.root Elkies28.K28Z009.datum237.root
    56652 56653 56654
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum235 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum235 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum235 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum236 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum236 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum236 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum237 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum237 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum237 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56654, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143076) =
      [(56652, 2), (56653, 2), (56654, 2)])

/-- Fully split scalar CSR row 143077, above 704111. -/
theorem row_143077 : ordinaryPi (FullData.A.row (143077 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 704111) := ⟨Elkies28.K28Z009.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143077 : Fin 149155) 704111
    Elkies28.K28Z009.datum243.translatedRoot Elkies28.K28Z009.datum244.translatedRoot Elkies28.K28Z009.datum245.translatedRoot
    Elkies28.K28Z009.datum243.exponent Elkies28.K28Z009.datum244.exponent Elkies28.K28Z009.datum245.exponent
    Elkies28.K28Z009.datum243.root Elkies28.K28Z009.datum244.root Elkies28.K28Z009.datum245.root
    56660 56661 56662
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum243 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum243 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum243 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum244 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum244 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum244 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum245 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum245 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum245 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56662, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143077) =
      [(56660, 2), (56661, 2), (56662, 2)])

/-- Fully split scalar CSR row 143078, above 704153. -/
theorem row_143078 : ordinaryPi (FullData.A.row (143078 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 704153) := ⟨Elkies28.K28Z009.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143078 : Fin 149155) 704153
    Elkies28.K28Z009.datum249.translatedRoot Elkies28.K28Z009.datum250.translatedRoot Elkies28.K28Z009.datum251.translatedRoot
    Elkies28.K28Z009.datum249.exponent Elkies28.K28Z009.datum250.exponent Elkies28.K28Z009.datum251.exponent
    Elkies28.K28Z009.datum249.root Elkies28.K28Z009.datum250.root Elkies28.K28Z009.datum251.root
    56666 56667 56668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum249 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum249 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum249 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum250 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum250 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum250 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum251 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum251 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum251 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143078) =
      [(56666, 2), (56667, 2), (56668, 2)])

/-- Fully split scalar CSR row 143079, above 704281. -/
theorem row_143079 : ordinaryPi (FullData.A.row (143079 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 704281) := ⟨Elkies28.K28Z009.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143079 : Fin 149155) 704281
    Elkies28.K28Z009.datum260.translatedRoot Elkies28.K28Z009.datum261.translatedRoot Elkies28.K28Z009.datum262.translatedRoot
    Elkies28.K28Z009.datum260.exponent Elkies28.K28Z009.datum261.exponent Elkies28.K28Z009.datum262.exponent
    Elkies28.K28Z009.datum260.root Elkies28.K28Z009.datum261.root Elkies28.K28Z009.datum262.root
    56677 56678 56679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum260 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum260 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum260 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum261 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum261 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum261 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum262 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum262 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum262 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143079) =
      [(56677, 2), (56678, 2), (56679, 2)])

/-- Fully split scalar CSR row 143080, above 704299. -/
theorem row_143080 : ordinaryPi (FullData.A.row (143080 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 704299) := ⟨Elkies28.K28Z009.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143080 : Fin 149155) 704299
    Elkies28.K28Z009.datum263.translatedRoot Elkies28.K28Z009.datum264.translatedRoot Elkies28.K28Z009.datum265.translatedRoot
    Elkies28.K28Z009.datum263.exponent Elkies28.K28Z009.datum264.exponent Elkies28.K28Z009.datum265.exponent
    Elkies28.K28Z009.datum263.root Elkies28.K28Z009.datum264.root Elkies28.K28Z009.datum265.root
    56680 56681 56682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum263 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum263 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum263 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum264 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum264 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum264 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum265 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum265 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum265 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143080) =
      [(56680, 2), (56681, 2), (56682, 2)])

/-- Fully split scalar CSR row 143081, above 704447. -/
theorem row_143081 : ordinaryPi (FullData.A.row (143081 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 704447) := ⟨Elkies28.K28Z009.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143081 : Fin 149155) 704447
    Elkies28.K28Z009.datum273.translatedRoot Elkies28.K28Z009.datum274.translatedRoot Elkies28.K28Z009.datum275.translatedRoot
    Elkies28.K28Z009.datum273.exponent Elkies28.K28Z009.datum274.exponent Elkies28.K28Z009.datum275.exponent
    Elkies28.K28Z009.datum273.root Elkies28.K28Z009.datum274.root Elkies28.K28Z009.datum275.root
    56690 56691 56692
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum273 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum273 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum273 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum274 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum274 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum274 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum275 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum275 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum275 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56692, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143081) =
      [(56690, 2), (56691, 2), (56692, 2)])

/-- Fully split scalar CSR row 143082, above 704617. -/
theorem row_143082 : ordinaryPi (FullData.A.row (143082 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 704617) := ⟨Elkies28.K28Z009.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143082 : Fin 149155) 704617
    Elkies28.K28Z009.datum282.translatedRoot Elkies28.K28Z009.datum283.translatedRoot Elkies28.K28Z009.datum284.translatedRoot
    Elkies28.K28Z009.datum282.exponent Elkies28.K28Z009.datum283.exponent Elkies28.K28Z009.datum284.exponent
    Elkies28.K28Z009.datum282.root Elkies28.K28Z009.datum283.root Elkies28.K28Z009.datum284.root
    56699 56700 56701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum282 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum282 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum282 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum283 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum283 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum283 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum284 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum284 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum284 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143082) =
      [(56699, 2), (56700, 2), (56701, 2)])

/-- Fully split scalar CSR row 143083, above 704771. -/
theorem row_143083 : ordinaryPi (FullData.A.row (143083 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 704771) := ⟨Elkies28.K28Z009.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143083 : Fin 149155) 704771
    Elkies28.K28Z009.datum291.translatedRoot Elkies28.K28Z009.datum292.translatedRoot Elkies28.K28Z009.datum293.translatedRoot
    Elkies28.K28Z009.datum291.exponent Elkies28.K28Z009.datum292.exponent Elkies28.K28Z009.datum293.exponent
    Elkies28.K28Z009.datum291.root Elkies28.K28Z009.datum292.root Elkies28.K28Z009.datum293.root
    56708 56709 56710
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum291 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum291 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum291 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum292 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum292 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum292 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum293 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum293 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum293 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56710, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143083) =
      [(56708, 2), (56709, 2), (56710, 2)])

/-- Fully split scalar CSR row 143084, above 704819. -/
theorem row_143084 : ordinaryPi (FullData.A.row (143084 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 704819) := ⟨Elkies28.K28Z009.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143084 : Fin 149155) 704819
    Elkies28.K28Z009.datum298.translatedRoot Elkies28.K28Z009.datum299.translatedRoot Elkies28.K28Z009.datum300.translatedRoot
    Elkies28.K28Z009.datum298.exponent Elkies28.K28Z009.datum299.exponent Elkies28.K28Z009.datum300.exponent
    Elkies28.K28Z009.datum298.root Elkies28.K28Z009.datum299.root Elkies28.K28Z009.datum300.root
    56715 56716 56717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum298 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum298 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum298 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum299 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum299 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum299 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum300 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum300 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum300 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143084) =
      [(56715, 2), (56716, 2), (56717, 2)])

/-- Fully split scalar CSR row 143085, above 704929. -/
theorem row_143085 : ordinaryPi (FullData.A.row (143085 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 704929) := ⟨Elkies28.K28Z009.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143085 : Fin 149155) 704929
    Elkies28.K28Z009.datum306.translatedRoot Elkies28.K28Z009.datum307.translatedRoot Elkies28.K28Z009.datum308.translatedRoot
    Elkies28.K28Z009.datum306.exponent Elkies28.K28Z009.datum307.exponent Elkies28.K28Z009.datum308.exponent
    Elkies28.K28Z009.datum306.root Elkies28.K28Z009.datum307.root Elkies28.K28Z009.datum308.root
    56723 56724 56725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum306 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum306 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum306 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum307 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum307 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum307 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum308 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum308 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum308 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143085) =
      [(56723, 2), (56724, 2), (56725, 2)])

/-- Fully split scalar CSR row 143086, above 705031. -/
theorem row_143086 : ordinaryPi (FullData.A.row (143086 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 705031) := ⟨Elkies28.K28Z009.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143086 : Fin 149155) 705031
    Elkies28.K28Z009.datum315.translatedRoot Elkies28.K28Z009.datum316.translatedRoot Elkies28.K28Z009.datum317.translatedRoot
    Elkies28.K28Z009.datum315.exponent Elkies28.K28Z009.datum316.exponent Elkies28.K28Z009.datum317.exponent
    Elkies28.K28Z009.datum315.root Elkies28.K28Z009.datum316.root Elkies28.K28Z009.datum317.root
    56732 56733 56734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum315 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum315 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum315 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum316 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum316 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum316 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum317 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum317 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum317 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143086) =
      [(56732, 2), (56733, 2), (56734, 2)])

/-- Fully split scalar CSR row 143087, above 705119. -/
theorem row_143087 : ordinaryPi (FullData.A.row (143087 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 705119) := ⟨Elkies28.K28Z009.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143087 : Fin 149155) 705119
    Elkies28.K28Z009.datum324.translatedRoot Elkies28.K28Z009.datum325.translatedRoot Elkies28.K28Z009.datum326.translatedRoot
    Elkies28.K28Z009.datum324.exponent Elkies28.K28Z009.datum325.exponent Elkies28.K28Z009.datum326.exponent
    Elkies28.K28Z009.datum324.root Elkies28.K28Z009.datum325.root Elkies28.K28Z009.datum326.root
    56741 56742 56743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum324 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum324 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum324 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum325 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum325 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum325 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum326 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum326 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum326 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143087) =
      [(56741, 2), (56742, 2), (56743, 2)])

/-- Fully split scalar CSR row 143088, above 705421. -/
theorem row_143088 : ordinaryPi (FullData.A.row (143088 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 705421) := ⟨Elkies28.K28Z009.datum337.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143088 : Fin 149155) 705421
    Elkies28.K28Z009.datum337.translatedRoot Elkies28.K28Z009.datum338.translatedRoot Elkies28.K28Z009.datum339.translatedRoot
    Elkies28.K28Z009.datum337.exponent Elkies28.K28Z009.datum338.exponent Elkies28.K28Z009.datum339.exponent
    Elkies28.K28Z009.datum337.root Elkies28.K28Z009.datum338.root Elkies28.K28Z009.datum339.root
    56754 56755 56756
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum337 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum337 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum337 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum338 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum338 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum338 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum339 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum339 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum339 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56756, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143088) =
      [(56754, 2), (56755, 2), (56756, 2)])

/-- Fully split scalar CSR row 143089, above 705533. -/
theorem row_143089 : ordinaryPi (FullData.A.row (143089 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 705533) := ⟨Elkies28.K28Z009.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143089 : Fin 149155) 705533
    Elkies28.K28Z009.datum346.translatedRoot Elkies28.K28Z009.datum347.translatedRoot Elkies28.K28Z009.datum348.translatedRoot
    Elkies28.K28Z009.datum346.exponent Elkies28.K28Z009.datum347.exponent Elkies28.K28Z009.datum348.exponent
    Elkies28.K28Z009.datum346.root Elkies28.K28Z009.datum347.root Elkies28.K28Z009.datum348.root
    56763 56764 56765
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum346 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum346 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum346 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum347 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum347 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum347 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum348 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum348 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum348 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56765, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143089) =
      [(56763, 2), (56764, 2), (56765, 2)])

/-- Fully split scalar CSR row 143090, above 705559. -/
theorem row_143090 : ordinaryPi (FullData.A.row (143090 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 705559) := ⟨Elkies28.K28Z009.datum349.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143090 : Fin 149155) 705559
    Elkies28.K28Z009.datum349.translatedRoot Elkies28.K28Z009.datum350.translatedRoot Elkies28.K28Z009.datum351.translatedRoot
    Elkies28.K28Z009.datum349.exponent Elkies28.K28Z009.datum350.exponent Elkies28.K28Z009.datum351.exponent
    Elkies28.K28Z009.datum349.root Elkies28.K28Z009.datum350.root Elkies28.K28Z009.datum351.root
    56766 56767 56768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum349 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum349 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum349 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum350 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum350 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum350 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum351 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum351 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum351 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143090) =
      [(56766, 2), (56767, 2), (56768, 2)])

/-- Fully split scalar CSR row 143091, above 705643. -/
theorem row_143091 : ordinaryPi (FullData.A.row (143091 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 705643) := ⟨Elkies28.K28Z009.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143091 : Fin 149155) 705643
    Elkies28.K28Z009.datum353.translatedRoot Elkies28.K28Z009.datum354.translatedRoot Elkies28.K28Z009.datum355.translatedRoot
    Elkies28.K28Z009.datum353.exponent Elkies28.K28Z009.datum354.exponent Elkies28.K28Z009.datum355.exponent
    Elkies28.K28Z009.datum353.root Elkies28.K28Z009.datum354.root Elkies28.K28Z009.datum355.root
    56770 56771 56772
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum353 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum353 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum353 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum354 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum354 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum354 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum355 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum355 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum355 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56772, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143091) =
      [(56770, 2), (56771, 2), (56772, 2)])

/-- Fully split scalar CSR row 143092, above 705827. -/
theorem row_143092 : ordinaryPi (FullData.A.row (143092 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 705827) := ⟨Elkies28.K28Z009.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143092 : Fin 149155) 705827
    Elkies28.K28Z009.datum362.translatedRoot Elkies28.K28Z009.datum363.translatedRoot Elkies28.K28Z009.datum364.translatedRoot
    Elkies28.K28Z009.datum362.exponent Elkies28.K28Z009.datum363.exponent Elkies28.K28Z009.datum364.exponent
    Elkies28.K28Z009.datum362.root Elkies28.K28Z009.datum363.root Elkies28.K28Z009.datum364.root
    56779 56780 56781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum362 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum362 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum362 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum363 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum363 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum363 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum364 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum364 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum364 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143092) =
      [(56779, 2), (56780, 2), (56781, 2)])

/-- Fully split scalar CSR row 143093, above 705973. -/
theorem row_143093 : ordinaryPi (FullData.A.row (143093 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 705973) := ⟨Elkies28.K28Z009.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143093 : Fin 149155) 705973
    Elkies28.K28Z009.datum369.translatedRoot Elkies28.K28Z009.datum370.translatedRoot Elkies28.K28Z009.datum371.translatedRoot
    Elkies28.K28Z009.datum369.exponent Elkies28.K28Z009.datum370.exponent Elkies28.K28Z009.datum371.exponent
    Elkies28.K28Z009.datum369.root Elkies28.K28Z009.datum370.root Elkies28.K28Z009.datum371.root
    56786 56787 56788
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum369 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum369 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum369 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum370 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum370 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum370 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum371 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum371 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum371 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56788, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143093) =
      [(56786, 2), (56787, 2), (56788, 2)])

/-- Fully split scalar CSR row 143094, above 706151. -/
theorem row_143094 : ordinaryPi (FullData.A.row (143094 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 706151) := ⟨Elkies28.K28Z009.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143094 : Fin 149155) 706151
    Elkies28.K28Z009.datum381.translatedRoot Elkies28.K28Z009.datum382.translatedRoot Elkies28.K28Z009.datum383.translatedRoot
    Elkies28.K28Z009.datum381.exponent Elkies28.K28Z009.datum382.exponent Elkies28.K28Z009.datum383.exponent
    Elkies28.K28Z009.datum381.root Elkies28.K28Z009.datum382.root Elkies28.K28Z009.datum383.root
    56798 56799 56800
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum381 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum381 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum381 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum382 ∈ Elkies28.K28C283.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum382 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum382 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum383 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum383 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum383 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56800, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143094) =
      [(56798, 2), (56799, 2), (56800, 2)])

/-- Fully split scalar CSR row 143095, above 706213. -/
theorem row_143095 : ordinaryPi (FullData.A.row (143095 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 706213) := ⟨Elkies28.K28Z009.datum387.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143095 : Fin 149155) 706213
    Elkies28.K28Z009.datum387.translatedRoot Elkies28.K28Z009.datum388.translatedRoot Elkies28.K28Z009.datum389.translatedRoot
    Elkies28.K28Z009.datum387.exponent Elkies28.K28Z009.datum388.exponent Elkies28.K28Z009.datum389.exponent
    Elkies28.K28Z009.datum387.root Elkies28.K28Z009.datum388.root Elkies28.K28Z009.datum389.root
    56804 56805 56806
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum387 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum387 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum387 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum388 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum388 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum388 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum389 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum389 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum389 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56806, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143095) =
      [(56804, 2), (56805, 2), (56806, 2)])

/-- Fully split scalar CSR row 143096, above 706337. -/
theorem row_143096 : ordinaryPi (FullData.A.row (143096 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 706337) := ⟨Elkies28.K28Z009.datum395.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143096 : Fin 149155) 706337
    Elkies28.K28Z009.datum395.translatedRoot Elkies28.K28Z009.datum396.translatedRoot Elkies28.K28Z009.datum397.translatedRoot
    Elkies28.K28Z009.datum395.exponent Elkies28.K28Z009.datum396.exponent Elkies28.K28Z009.datum397.exponent
    Elkies28.K28Z009.datum395.root Elkies28.K28Z009.datum396.root Elkies28.K28Z009.datum397.root
    56812 56813 56814
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum395 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum395 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum395 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum396 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum396 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum396 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum397 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum397 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum397 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56814, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143096) =
      [(56812, 2), (56813, 2), (56814, 2)])

/-- Fully split scalar CSR row 143097, above 706403. -/
theorem row_143097 : ordinaryPi (FullData.A.row (143097 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 706403) := ⟨Elkies28.K28Z009.datum401.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143097 : Fin 149155) 706403
    Elkies28.K28Z009.datum401.translatedRoot Elkies28.K28Z009.datum402.translatedRoot Elkies28.K28Z009.datum403.translatedRoot
    Elkies28.K28Z009.datum401.exponent Elkies28.K28Z009.datum402.exponent Elkies28.K28Z009.datum403.exponent
    Elkies28.K28Z009.datum401.root Elkies28.K28Z009.datum402.root Elkies28.K28Z009.datum403.root
    56818 56819 56820
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum401 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum401 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum401 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum402 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum402 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum402 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum403 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum403 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum403 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56820, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143097) =
      [(56818, 2), (56819, 2), (56820, 2)])

/-- Fully split scalar CSR row 143098, above 706463. -/
theorem row_143098 : ordinaryPi (FullData.A.row (143098 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 706463) := ⟨Elkies28.K28Z009.datum406.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143098 : Fin 149155) 706463
    Elkies28.K28Z009.datum406.translatedRoot Elkies28.K28Z009.datum407.translatedRoot Elkies28.K28Z009.datum408.translatedRoot
    Elkies28.K28Z009.datum406.exponent Elkies28.K28Z009.datum407.exponent Elkies28.K28Z009.datum408.exponent
    Elkies28.K28Z009.datum406.root Elkies28.K28Z009.datum407.root Elkies28.K28Z009.datum408.root
    56823 56824 56825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum406 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum406 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum406 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum407 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum407 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum407 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum408 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum408 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum408 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143098) =
      [(56823, 2), (56824, 2), (56825, 2)])

/-- Fully split scalar CSR row 143099, above 706481. -/
theorem row_143099 : ordinaryPi (FullData.A.row (143099 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 706481) := ⟨Elkies28.K28Z009.datum409.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143099 : Fin 149155) 706481
    Elkies28.K28Z009.datum409.translatedRoot Elkies28.K28Z009.datum410.translatedRoot Elkies28.K28Z009.datum411.translatedRoot
    Elkies28.K28Z009.datum409.exponent Elkies28.K28Z009.datum410.exponent Elkies28.K28Z009.datum411.exponent
    Elkies28.K28Z009.datum409.root Elkies28.K28Z009.datum410.root Elkies28.K28Z009.datum411.root
    56826 56827 56828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum409 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum409 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum409 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum410 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum410 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum410 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum411 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum411 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum411 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143099) =
      [(56826, 2), (56827, 2), (56828, 2)])

/-- Fully split scalar CSR row 143100, above 706547. -/
theorem row_143100 : ordinaryPi (FullData.A.row (143100 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 706547) := ⟨Elkies28.K28Z009.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143100 : Fin 149155) 706547
    Elkies28.K28Z009.datum415.translatedRoot Elkies28.K28Z009.datum416.translatedRoot Elkies28.K28Z009.datum417.translatedRoot
    Elkies28.K28Z009.datum415.exponent Elkies28.K28Z009.datum416.exponent Elkies28.K28Z009.datum417.exponent
    Elkies28.K28Z009.datum415.root Elkies28.K28Z009.datum416.root Elkies28.K28Z009.datum417.root
    56832 56833 56834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum415 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum415 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum415 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum416 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum416 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum416 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum417 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum417 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum417 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143100) =
      [(56832, 2), (56833, 2), (56834, 2)])

/-- Fully split scalar CSR row 143101, above 706603. -/
theorem row_143101 : ordinaryPi (FullData.A.row (143101 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 706603) := ⟨Elkies28.K28Z009.datum419.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143101 : Fin 149155) 706603
    Elkies28.K28Z009.datum419.translatedRoot Elkies28.K28Z009.datum420.translatedRoot Elkies28.K28Z009.datum421.translatedRoot
    Elkies28.K28Z009.datum419.exponent Elkies28.K28Z009.datum420.exponent Elkies28.K28Z009.datum421.exponent
    Elkies28.K28Z009.datum419.root Elkies28.K28Z009.datum420.root Elkies28.K28Z009.datum421.root
    56836 56837 56838
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum419 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum419 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum419 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum420 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum420 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum420 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum421 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum421 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum421 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56838, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143101) =
      [(56836, 2), (56837, 2), (56838, 2)])

/-- Fully split scalar CSR row 143102, above 706613. -/
theorem row_143102 : ordinaryPi (FullData.A.row (143102 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 706613) := ⟨Elkies28.K28Z009.datum422.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143102 : Fin 149155) 706613
    Elkies28.K28Z009.datum422.translatedRoot Elkies28.K28Z009.datum423.translatedRoot Elkies28.K28Z009.datum424.translatedRoot
    Elkies28.K28Z009.datum422.exponent Elkies28.K28Z009.datum423.exponent Elkies28.K28Z009.datum424.exponent
    Elkies28.K28Z009.datum422.root Elkies28.K28Z009.datum423.root Elkies28.K28Z009.datum424.root
    56839 56840 56841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum422 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum422 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum422 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum423 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum423 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum423 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum424 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum424 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum424 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143102) =
      [(56839, 2), (56840, 2), (56841, 2)])

/-- Fully split scalar CSR row 143103, above 706631. -/
theorem row_143103 : ordinaryPi (FullData.A.row (143103 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 706631) := ⟨Elkies28.K28Z009.datum426.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143103 : Fin 149155) 706631
    Elkies28.K28Z009.datum426.translatedRoot Elkies28.K28Z009.datum427.translatedRoot Elkies28.K28Z009.datum428.translatedRoot
    Elkies28.K28Z009.datum426.exponent Elkies28.K28Z009.datum427.exponent Elkies28.K28Z009.datum428.exponent
    Elkies28.K28Z009.datum426.root Elkies28.K28Z009.datum427.root Elkies28.K28Z009.datum428.root
    56843 56844 56845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum426 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum426 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum426 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum427 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum427 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum427 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum428 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum428 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum428 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143103) =
      [(56843, 2), (56844, 2), (56845, 2)])

/-- Fully split scalar CSR row 143104, above 706669. -/
theorem row_143104 : ordinaryPi (FullData.A.row (143104 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 706669) := ⟨Elkies28.K28Z009.datum431.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143104 : Fin 149155) 706669
    Elkies28.K28Z009.datum431.translatedRoot Elkies28.K28Z009.datum432.translatedRoot Elkies28.K28Z009.datum433.translatedRoot
    Elkies28.K28Z009.datum431.exponent Elkies28.K28Z009.datum432.exponent Elkies28.K28Z009.datum433.exponent
    Elkies28.K28Z009.datum431.root Elkies28.K28Z009.datum432.root Elkies28.K28Z009.datum433.root
    56848 56849 56850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum431 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum431 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum431 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum432 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum432 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum432 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum433 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum433 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum433 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143104) =
      [(56848, 2), (56849, 2), (56850, 2)])

/-- Fully split scalar CSR row 143105, above 706709. -/
theorem row_143105 : ordinaryPi (FullData.A.row (143105 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 706709) := ⟨Elkies28.K28Z009.datum436.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143105 : Fin 149155) 706709
    Elkies28.K28Z009.datum436.translatedRoot Elkies28.K28Z009.datum437.translatedRoot Elkies28.K28Z009.datum438.translatedRoot
    Elkies28.K28Z009.datum436.exponent Elkies28.K28Z009.datum437.exponent Elkies28.K28Z009.datum438.exponent
    Elkies28.K28Z009.datum436.root Elkies28.K28Z009.datum437.root Elkies28.K28Z009.datum438.root
    56853 56854 56855
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum436 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum436 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum436 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum437 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum437 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum437 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum438 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum438 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum438 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56855, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143105) =
      [(56853, 2), (56854, 2), (56855, 2)])

/-- Fully split scalar CSR row 143106, above 706793. -/
theorem row_143106 : ordinaryPi (FullData.A.row (143106 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 706793) := ⟨Elkies28.K28Z009.datum444.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143106 : Fin 149155) 706793
    Elkies28.K28Z009.datum444.translatedRoot Elkies28.K28Z009.datum445.translatedRoot Elkies28.K28Z009.datum446.translatedRoot
    Elkies28.K28Z009.datum444.exponent Elkies28.K28Z009.datum445.exponent Elkies28.K28Z009.datum446.exponent
    Elkies28.K28Z009.datum444.root Elkies28.K28Z009.datum445.root Elkies28.K28Z009.datum446.root
    56861 56862 56863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum444 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum444 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum444 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum445 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum445 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum445 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum446 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum446 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum446 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143106) =
      [(56861, 2), (56862, 2), (56863, 2)])

/-- Fully split scalar CSR row 143107, above 706847. -/
theorem row_143107 : ordinaryPi (FullData.A.row (143107 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 706847) := ⟨Elkies28.K28Z009.datum450.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143107 : Fin 149155) 706847
    Elkies28.K28Z009.datum450.translatedRoot Elkies28.K28Z009.datum451.translatedRoot Elkies28.K28Z009.datum452.translatedRoot
    Elkies28.K28Z009.datum450.exponent Elkies28.K28Z009.datum451.exponent Elkies28.K28Z009.datum452.exponent
    Elkies28.K28Z009.datum450.root Elkies28.K28Z009.datum451.root Elkies28.K28Z009.datum452.root
    56867 56868 56869
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum450 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum450 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum450 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum451 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum451 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum451 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum452 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum452 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum452 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56869, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143107) =
      [(56867, 2), (56868, 2), (56869, 2)])

/-- Fully split scalar CSR row 143108, above 707099. -/
theorem row_143108 : ordinaryPi (FullData.A.row (143108 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 707099) := ⟨Elkies28.K28Z009.datum461.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143108 : Fin 149155) 707099
    Elkies28.K28Z009.datum461.translatedRoot Elkies28.K28Z009.datum462.translatedRoot Elkies28.K28Z009.datum463.translatedRoot
    Elkies28.K28Z009.datum461.exponent Elkies28.K28Z009.datum462.exponent Elkies28.K28Z009.datum463.exponent
    Elkies28.K28Z009.datum461.root Elkies28.K28Z009.datum462.root Elkies28.K28Z009.datum463.root
    56878 56879 56880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum461 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum461 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum461 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum462 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum462 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum462 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum463 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum463 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum463 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143108) =
      [(56878, 2), (56879, 2), (56880, 2)])

/-- Fully split scalar CSR row 143109, above 707159. -/
theorem row_143109 : ordinaryPi (FullData.A.row (143109 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 707159) := ⟨Elkies28.K28Z009.datum465.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143109 : Fin 149155) 707159
    Elkies28.K28Z009.datum465.translatedRoot Elkies28.K28Z009.datum466.translatedRoot Elkies28.K28Z009.datum467.translatedRoot
    Elkies28.K28Z009.datum465.exponent Elkies28.K28Z009.datum466.exponent Elkies28.K28Z009.datum467.exponent
    Elkies28.K28Z009.datum465.root Elkies28.K28Z009.datum466.root Elkies28.K28Z009.datum467.root
    56882 56883 56884
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum465 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum465 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum465 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum466 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum466 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum466 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum466 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum466 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum467 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum467 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum467 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56884, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143109) =
      [(56882, 2), (56883, 2), (56884, 2)])

/-- Fully split scalar CSR row 143110, above 707191. -/
theorem row_143110 : ordinaryPi (FullData.A.row (143110 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 707191) := ⟨Elkies28.K28Z009.datum469.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143110 : Fin 149155) 707191
    Elkies28.K28Z009.datum469.translatedRoot Elkies28.K28Z009.datum470.translatedRoot Elkies28.K28Z009.datum471.translatedRoot
    Elkies28.K28Z009.datum469.exponent Elkies28.K28Z009.datum470.exponent Elkies28.K28Z009.datum471.exponent
    Elkies28.K28Z009.datum469.root Elkies28.K28Z009.datum470.root Elkies28.K28Z009.datum471.root
    56886 56887 56888
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum469 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum469 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum469 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum470 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum470 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum470 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum471 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum471 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum471 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56888, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143110) =
      [(56886, 2), (56887, 2), (56888, 2)])

/-- Fully split scalar CSR row 143111, above 707261. -/
theorem row_143111 : ordinaryPi (FullData.A.row (143111 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 707261) := ⟨Elkies28.K28Z009.datum474.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143111 : Fin 149155) 707261
    Elkies28.K28Z009.datum474.translatedRoot Elkies28.K28Z009.datum475.translatedRoot Elkies28.K28Z009.datum476.translatedRoot
    Elkies28.K28Z009.datum474.exponent Elkies28.K28Z009.datum475.exponent Elkies28.K28Z009.datum476.exponent
    Elkies28.K28Z009.datum474.root Elkies28.K28Z009.datum475.root Elkies28.K28Z009.datum476.root
    56891 56892 56893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum474 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum474 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum474 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum475 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum475 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum475 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum476 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum476 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum476 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143111) =
      [(56891, 2), (56892, 2), (56893, 2)])

/-- Fully split scalar CSR row 143112, above 707341. -/
theorem row_143112 : ordinaryPi (FullData.A.row (143112 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 707341) := ⟨Elkies28.K28Z009.datum480.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143112 : Fin 149155) 707341
    Elkies28.K28Z009.datum480.translatedRoot Elkies28.K28Z009.datum481.translatedRoot Elkies28.K28Z009.datum482.translatedRoot
    Elkies28.K28Z009.datum480.exponent Elkies28.K28Z009.datum481.exponent Elkies28.K28Z009.datum482.exponent
    Elkies28.K28Z009.datum480.root Elkies28.K28Z009.datum481.root Elkies28.K28Z009.datum482.root
    56897 56898 56899
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum480 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum480 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum480 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum481 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum481 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum481 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum482 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum482 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum482 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56899, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143112) =
      [(56897, 2), (56898, 2), (56899, 2)])

/-- Fully split scalar CSR row 143113, above 707359. -/
theorem row_143113 : ordinaryPi (FullData.A.row (143113 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 707359) := ⟨Elkies28.K28Z009.datum483.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143113 : Fin 149155) 707359
    Elkies28.K28Z009.datum483.translatedRoot Elkies28.K28Z009.datum484.translatedRoot Elkies28.K28Z009.datum485.translatedRoot
    Elkies28.K28Z009.datum483.exponent Elkies28.K28Z009.datum484.exponent Elkies28.K28Z009.datum485.exponent
    Elkies28.K28Z009.datum483.root Elkies28.K28Z009.datum484.root Elkies28.K28Z009.datum485.root
    56900 56901 56902
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum483 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum483 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum483 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum484 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum484 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum484 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum485 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum485 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum485 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56902, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143113) =
      [(56900, 2), (56901, 2), (56902, 2)])

/-- Fully split scalar CSR row 143114, above 707437. -/
theorem row_143114 : ordinaryPi (FullData.A.row (143114 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 707437) := ⟨Elkies28.K28Z009.datum488.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143114 : Fin 149155) 707437
    Elkies28.K28Z009.datum488.translatedRoot Elkies28.K28Z009.datum489.translatedRoot Elkies28.K28Z009.datum490.translatedRoot
    Elkies28.K28Z009.datum488.exponent Elkies28.K28Z009.datum489.exponent Elkies28.K28Z009.datum490.exponent
    Elkies28.K28Z009.datum488.root Elkies28.K28Z009.datum489.root Elkies28.K28Z009.datum490.root
    56905 56906 56907
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum488 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum488 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum488 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum489 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum489 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum489 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum490 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum490 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum490 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56907, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143114) =
      [(56905, 2), (56906, 2), (56907, 2)])

/-- Fully split scalar CSR row 143115, above 707573. -/
theorem row_143115 : ordinaryPi (FullData.A.row (143115 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 707573) := ⟨Elkies28.K28Z009.datum495.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143115 : Fin 149155) 707573
    Elkies28.K28Z009.datum495.translatedRoot Elkies28.K28Z009.datum496.translatedRoot Elkies28.K28Z009.datum497.translatedRoot
    Elkies28.K28Z009.datum495.exponent Elkies28.K28Z009.datum496.exponent Elkies28.K28Z009.datum497.exponent
    Elkies28.K28Z009.datum495.root Elkies28.K28Z009.datum496.root Elkies28.K28Z009.datum497.root
    56912 56913 56914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum495 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum495 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum495 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum496 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum496 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum496 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum497 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum497 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum497 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143115) =
      [(56912, 2), (56913, 2), (56914, 2)])

/-- Fully split scalar CSR row 143116, above 707633. -/
theorem row_143116 : ordinaryPi (FullData.A.row (143116 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 707633) := ⟨Elkies28.K28Z009.datum498.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143116 : Fin 149155) 707633
    Elkies28.K28Z009.datum498.translatedRoot Elkies28.K28Z009.datum499.translatedRoot Elkies28.K28Z009.datum500.translatedRoot
    Elkies28.K28Z009.datum498.exponent Elkies28.K28Z009.datum499.exponent Elkies28.K28Z009.datum500.exponent
    Elkies28.K28Z009.datum498.root Elkies28.K28Z009.datum499.root Elkies28.K28Z009.datum500.root
    56915 56916 56917
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum498 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum498 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum498 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum499 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum499 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum499 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum500 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum500 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum500 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56917, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143116) =
      [(56915, 2), (56916, 2), (56917, 2)])

/-- Fully split scalar CSR row 143117, above 707801. -/
theorem row_143117 : ordinaryPi (FullData.A.row (143117 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 707801) := ⟨Elkies28.K28Z009.datum510.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143117 : Fin 149155) 707801
    Elkies28.K28Z009.datum510.translatedRoot Elkies28.K28Z009.datum511.translatedRoot Elkies28.K28Z009.datum512.translatedRoot
    Elkies28.K28Z009.datum510.exponent Elkies28.K28Z009.datum511.exponent Elkies28.K28Z009.datum512.exponent
    Elkies28.K28Z009.datum510.root Elkies28.K28Z009.datum511.root Elkies28.K28Z009.datum512.root
    56927 56928 56929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum510 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum510 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum510 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum511 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum511 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum511 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum512 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum512 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum512 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143117) =
      [(56927, 2), (56928, 2), (56929, 2)])

/-- Fully split scalar CSR row 143118, above 707873. -/
theorem row_143118 : ordinaryPi (FullData.A.row (143118 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 707873) := ⟨Elkies28.K28Z009.datum517.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143118 : Fin 149155) 707873
    Elkies28.K28Z009.datum517.translatedRoot Elkies28.K28Z009.datum518.translatedRoot Elkies28.K28Z009.datum519.translatedRoot
    Elkies28.K28Z009.datum517.exponent Elkies28.K28Z009.datum518.exponent Elkies28.K28Z009.datum519.exponent
    Elkies28.K28Z009.datum517.root Elkies28.K28Z009.datum518.root Elkies28.K28Z009.datum519.root
    56934 56935 56936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum517 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum517 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum517 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum518 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum518 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum518 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum519 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum519 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum519 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143118) =
      [(56934, 2), (56935, 2), (56936, 2)])

/-- Fully split scalar CSR row 143119, above 707929. -/
theorem row_143119 : ordinaryPi (FullData.A.row (143119 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 707929) := ⟨Elkies28.K28Z009.datum523.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143119 : Fin 149155) 707929
    Elkies28.K28Z009.datum523.translatedRoot Elkies28.K28Z009.datum524.translatedRoot Elkies28.K28Z009.datum525.translatedRoot
    Elkies28.K28Z009.datum523.exponent Elkies28.K28Z009.datum524.exponent Elkies28.K28Z009.datum525.exponent
    Elkies28.K28Z009.datum523.root Elkies28.K28Z009.datum524.root Elkies28.K28Z009.datum525.root
    56940 56941 56942
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum523 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum523 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum523 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum524 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum524 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum524 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum525 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum525 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum525 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56942, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143119) =
      [(56940, 2), (56941, 2), (56942, 2)])

/-- Fully split scalar CSR row 143120, above 707969. -/
theorem row_143120 : ordinaryPi (FullData.A.row (143120 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 707969) := ⟨Elkies28.K28Z009.datum529.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143120 : Fin 149155) 707969
    Elkies28.K28Z009.datum529.translatedRoot Elkies28.K28Z009.datum530.translatedRoot Elkies28.K28Z009.datum531.translatedRoot
    Elkies28.K28Z009.datum529.exponent Elkies28.K28Z009.datum530.exponent Elkies28.K28Z009.datum531.exponent
    Elkies28.K28Z009.datum529.root Elkies28.K28Z009.datum530.root Elkies28.K28Z009.datum531.root
    56946 56947 56948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum529 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum529 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum529 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum530 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum530 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum530 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum531 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum531 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum531 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143120) =
      [(56946, 2), (56947, 2), (56948, 2)])

/-- Fully split scalar CSR row 143121, above 708007. -/
theorem row_143121 : ordinaryPi (FullData.A.row (143121 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708007) := ⟨Elkies28.K28Z009.datum533.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143121 : Fin 149155) 708007
    Elkies28.K28Z009.datum533.translatedRoot Elkies28.K28Z009.datum534.translatedRoot Elkies28.K28Z009.datum535.translatedRoot
    Elkies28.K28Z009.datum533.exponent Elkies28.K28Z009.datum534.exponent Elkies28.K28Z009.datum535.exponent
    Elkies28.K28Z009.datum533.root Elkies28.K28Z009.datum534.root Elkies28.K28Z009.datum535.root
    56950 56951 56952
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum533 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum533 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum533 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum534 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum534 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum534 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum535 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum535 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum535 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56952, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143121) =
      [(56950, 2), (56951, 2), (56952, 2)])

/-- Fully split scalar CSR row 143122, above 708023. -/
theorem row_143122 : ordinaryPi (FullData.A.row (143122 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708023) := ⟨Elkies28.K28Z009.datum537.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143122 : Fin 149155) 708023
    Elkies28.K28Z009.datum537.translatedRoot Elkies28.K28Z009.datum538.translatedRoot Elkies28.K28Z009.datum539.translatedRoot
    Elkies28.K28Z009.datum537.exponent Elkies28.K28Z009.datum538.exponent Elkies28.K28Z009.datum539.exponent
    Elkies28.K28Z009.datum537.root Elkies28.K28Z009.datum538.root Elkies28.K28Z009.datum539.root
    56954 56955 56956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum537 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum537 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum537 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum538 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum538 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum538 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum539 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum539 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum539 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143122) =
      [(56954, 2), (56955, 2), (56956, 2)])

/-- Fully split scalar CSR row 143123, above 708031. -/
theorem row_143123 : ordinaryPi (FullData.A.row (143123 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708031) := ⟨Elkies28.K28Z009.datum540.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143123 : Fin 149155) 708031
    Elkies28.K28Z009.datum540.translatedRoot Elkies28.K28Z009.datum541.translatedRoot Elkies28.K28Z009.datum542.translatedRoot
    Elkies28.K28Z009.datum540.exponent Elkies28.K28Z009.datum541.exponent Elkies28.K28Z009.datum542.exponent
    Elkies28.K28Z009.datum540.root Elkies28.K28Z009.datum541.root Elkies28.K28Z009.datum542.root
    56957 56958 56959
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum540 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum540 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum540 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum540 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum540 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum541 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum541 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum541 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum542 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum542 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum542 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56959, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143123) =
      [(56957, 2), (56958, 2), (56959, 2)])

/-- Fully split scalar CSR row 143124, above 708161. -/
theorem row_143124 : ordinaryPi (FullData.A.row (143124 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708161) := ⟨Elkies28.K28Z009.datum548.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143124 : Fin 149155) 708161
    Elkies28.K28Z009.datum548.translatedRoot Elkies28.K28Z009.datum549.translatedRoot Elkies28.K28Z009.datum550.translatedRoot
    Elkies28.K28Z009.datum548.exponent Elkies28.K28Z009.datum549.exponent Elkies28.K28Z009.datum550.exponent
    Elkies28.K28Z009.datum548.root Elkies28.K28Z009.datum549.root Elkies28.K28Z009.datum550.root
    56965 56966 56967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum548 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum548 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum548 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum549 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum549 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum549 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum550 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum550 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum550 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143124) =
      [(56965, 2), (56966, 2), (56967, 2)])

/-- Fully split scalar CSR row 143125, above 708179. -/
theorem row_143125 : ordinaryPi (FullData.A.row (143125 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708179) := ⟨Elkies28.K28Z009.datum551.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143125 : Fin 149155) 708179
    Elkies28.K28Z009.datum551.translatedRoot Elkies28.K28Z009.datum552.translatedRoot Elkies28.K28Z009.datum553.translatedRoot
    Elkies28.K28Z009.datum551.exponent Elkies28.K28Z009.datum552.exponent Elkies28.K28Z009.datum553.exponent
    Elkies28.K28Z009.datum551.root Elkies28.K28Z009.datum552.root Elkies28.K28Z009.datum553.root
    56968 56969 56970
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum551 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum551 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum551 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum552 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum552 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum552 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum553 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum553 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum553 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56970, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143125) =
      [(56968, 2), (56969, 2), (56970, 2)])

/-- Fully split scalar CSR row 143126, above 708199. -/
theorem row_143126 : ordinaryPi (FullData.A.row (143126 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708199) := ⟨Elkies28.K28Z009.datum554.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143126 : Fin 149155) 708199
    Elkies28.K28Z009.datum554.translatedRoot Elkies28.K28Z009.datum555.translatedRoot Elkies28.K28Z009.datum556.translatedRoot
    Elkies28.K28Z009.datum554.exponent Elkies28.K28Z009.datum555.exponent Elkies28.K28Z009.datum556.exponent
    Elkies28.K28Z009.datum554.root Elkies28.K28Z009.datum555.root Elkies28.K28Z009.datum556.root
    56971 56972 56973
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum554 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum554 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum554 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum555 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum555 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum555 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum556 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum556 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum556 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56973, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143126) =
      [(56971, 2), (56972, 2), (56973, 2)])

/-- Fully split scalar CSR row 143127, above 708371. -/
theorem row_143127 : ordinaryPi (FullData.A.row (143127 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708371) := ⟨Elkies28.K28Z009.datum568.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143127 : Fin 149155) 708371
    Elkies28.K28Z009.datum568.translatedRoot Elkies28.K28Z009.datum569.translatedRoot Elkies28.K28Z009.datum570.translatedRoot
    Elkies28.K28Z009.datum568.exponent Elkies28.K28Z009.datum569.exponent Elkies28.K28Z009.datum570.exponent
    Elkies28.K28Z009.datum568.root Elkies28.K28Z009.datum569.root Elkies28.K28Z009.datum570.root
    56985 56986 56987
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum568 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum568 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum568 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum569 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum569 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum569 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum570 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum570 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum570 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56987, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143127) =
      [(56985, 2), (56986, 2), (56987, 2)])

/-- Fully split scalar CSR row 143128, above 708403. -/
theorem row_143128 : ordinaryPi (FullData.A.row (143128 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708403) := ⟨Elkies28.K28Z009.datum571.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143128 : Fin 149155) 708403
    Elkies28.K28Z009.datum571.translatedRoot Elkies28.K28Z009.datum572.translatedRoot Elkies28.K28Z009.datum573.translatedRoot
    Elkies28.K28Z009.datum571.exponent Elkies28.K28Z009.datum572.exponent Elkies28.K28Z009.datum573.exponent
    Elkies28.K28Z009.datum571.root Elkies28.K28Z009.datum572.root Elkies28.K28Z009.datum573.root
    56988 56989 56990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum571 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum571 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum571 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum572 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum572 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum572 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum573 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum573 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum573 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143128) =
      [(56988, 2), (56989, 2), (56990, 2)])

/-- Fully split scalar CSR row 143129, above 708497. -/
theorem row_143129 : ordinaryPi (FullData.A.row (143129 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708497) := ⟨Elkies28.K28Z009.datum579.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143129 : Fin 149155) 708497
    Elkies28.K28Z009.datum579.translatedRoot Elkies28.K28Z009.datum580.translatedRoot Elkies28.K28Z009.datum581.translatedRoot
    Elkies28.K28Z009.datum579.exponent Elkies28.K28Z009.datum580.exponent Elkies28.K28Z009.datum581.exponent
    Elkies28.K28Z009.datum579.root Elkies28.K28Z009.datum580.root Elkies28.K28Z009.datum581.root
    56996 56997 56998
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum579 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum579 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum579 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum580 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum580 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum580 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum581 ∈ Elkies28.K28C284.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum581 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum581 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56998, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143129) =
      [(56996, 2), (56997, 2), (56998, 2)])

/-- Fully split scalar CSR row 143130, above 708559. -/
theorem row_143130 : ordinaryPi (FullData.A.row (143130 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708559) := ⟨Elkies28.K28Z009.datum583.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143130 : Fin 149155) 708559
    Elkies28.K28Z009.datum583.translatedRoot Elkies28.K28Z009.datum584.translatedRoot Elkies28.K28Z009.datum585.translatedRoot
    Elkies28.K28Z009.datum583.exponent Elkies28.K28Z009.datum584.exponent Elkies28.K28Z009.datum585.exponent
    Elkies28.K28Z009.datum583.root Elkies28.K28Z009.datum584.root Elkies28.K28Z009.datum585.root
    57000 57001 57002
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum583 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum583 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum583 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum584 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum584 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum584 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum585 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum585 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum585 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57002, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143130) =
      [(57000, 2), (57001, 2), (57002, 2)])

/-- Fully split scalar CSR row 143131, above 708563. -/
theorem row_143131 : ordinaryPi (FullData.A.row (143131 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708563) := ⟨Elkies28.K28Z009.datum586.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143131 : Fin 149155) 708563
    Elkies28.K28Z009.datum586.translatedRoot Elkies28.K28Z009.datum587.translatedRoot Elkies28.K28Z009.datum588.translatedRoot
    Elkies28.K28Z009.datum586.exponent Elkies28.K28Z009.datum587.exponent Elkies28.K28Z009.datum588.exponent
    Elkies28.K28Z009.datum586.root Elkies28.K28Z009.datum587.root Elkies28.K28Z009.datum588.root
    57003 57004 57005
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum586 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum586 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum586 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum587 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum587 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum587 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum588 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum588 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum588 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57005, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143131) =
      [(57003, 2), (57004, 2), (57005, 2)])

/-- Fully split scalar CSR row 143132, above 708593. -/
theorem row_143132 : ordinaryPi (FullData.A.row (143132 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708593) := ⟨Elkies28.K28Z009.datum590.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143132 : Fin 149155) 708593
    Elkies28.K28Z009.datum590.translatedRoot Elkies28.K28Z009.datum591.translatedRoot Elkies28.K28Z009.datum592.translatedRoot
    Elkies28.K28Z009.datum590.exponent Elkies28.K28Z009.datum591.exponent Elkies28.K28Z009.datum592.exponent
    Elkies28.K28Z009.datum590.root Elkies28.K28Z009.datum591.root Elkies28.K28Z009.datum592.root
    57007 57008 57009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum590 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum590 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum590 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum591 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum591 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum591 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum592 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum592 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum592 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143132) =
      [(57007, 2), (57008, 2), (57009, 2)])

/-- Fully split scalar CSR row 143133, above 708599. -/
theorem row_143133 : ordinaryPi (FullData.A.row (143133 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708599) := ⟨Elkies28.K28Z009.datum593.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143133 : Fin 149155) 708599
    Elkies28.K28Z009.datum593.translatedRoot Elkies28.K28Z009.datum594.translatedRoot Elkies28.K28Z009.datum595.translatedRoot
    Elkies28.K28Z009.datum593.exponent Elkies28.K28Z009.datum594.exponent Elkies28.K28Z009.datum595.exponent
    Elkies28.K28Z009.datum593.root Elkies28.K28Z009.datum594.root Elkies28.K28Z009.datum595.root
    57010 57011 57012
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum593 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum593 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum593 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum594 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum594 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum594 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum595 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum595 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum595 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57012, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143133) =
      [(57010, 2), (57011, 2), (57012, 2)])

/-- Fully split scalar CSR row 143134, above 708689. -/
theorem row_143134 : ordinaryPi (FullData.A.row (143134 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708689) := ⟨Elkies28.K28Z009.datum597.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143134 : Fin 149155) 708689
    Elkies28.K28Z009.datum597.translatedRoot Elkies28.K28Z009.datum598.translatedRoot Elkies28.K28Z009.datum599.translatedRoot
    Elkies28.K28Z009.datum597.exponent Elkies28.K28Z009.datum598.exponent Elkies28.K28Z009.datum599.exponent
    Elkies28.K28Z009.datum597.root Elkies28.K28Z009.datum598.root Elkies28.K28Z009.datum599.root
    57014 57015 57016
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum597 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum597 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum597 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum598 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum598 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum598 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum599 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum599 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum599 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57016, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143134) =
      [(57014, 2), (57015, 2), (57016, 2)])

/-- Fully split scalar CSR row 143135, above 708899. -/
theorem row_143135 : ordinaryPi (FullData.A.row (143135 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708899) := ⟨Elkies28.K28Z009.datum606.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143135 : Fin 149155) 708899
    Elkies28.K28Z009.datum606.translatedRoot Elkies28.K28Z009.datum607.translatedRoot Elkies28.K28Z009.datum608.translatedRoot
    Elkies28.K28Z009.datum606.exponent Elkies28.K28Z009.datum607.exponent Elkies28.K28Z009.datum608.exponent
    Elkies28.K28Z009.datum606.root Elkies28.K28Z009.datum607.root Elkies28.K28Z009.datum608.root
    57023 57024 57025
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum606 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum606 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum606 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum607 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum607 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum607 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum608 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum608 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum608 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57025, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143135) =
      [(57023, 2), (57024, 2), (57025, 2)])

/-- Fully split scalar CSR row 143136, above 708943. -/
theorem row_143136 : ordinaryPi (FullData.A.row (143136 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708943) := ⟨Elkies28.K28Z009.datum612.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143136 : Fin 149155) 708943
    Elkies28.K28Z009.datum612.translatedRoot Elkies28.K28Z009.datum613.translatedRoot Elkies28.K28Z009.datum614.translatedRoot
    Elkies28.K28Z009.datum612.exponent Elkies28.K28Z009.datum613.exponent Elkies28.K28Z009.datum614.exponent
    Elkies28.K28Z009.datum612.root Elkies28.K28Z009.datum613.root Elkies28.K28Z009.datum614.root
    57029 57030 57031
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum612 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum612 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum612 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum613 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum613 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum613 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum613 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum613 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum614 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum614 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum614 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum614 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum614 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57031, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143136) =
      [(57029, 2), (57030, 2), (57031, 2)])

/-- Fully split scalar CSR row 143137, above 708989. -/
theorem row_143137 : ordinaryPi (FullData.A.row (143137 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 708989) := ⟨Elkies28.K28Z009.datum617.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143137 : Fin 149155) 708989
    Elkies28.K28Z009.datum617.translatedRoot Elkies28.K28Z009.datum618.translatedRoot Elkies28.K28Z009.datum619.translatedRoot
    Elkies28.K28Z009.datum617.exponent Elkies28.K28Z009.datum618.exponent Elkies28.K28Z009.datum619.exponent
    Elkies28.K28Z009.datum617.root Elkies28.K28Z009.datum618.root Elkies28.K28Z009.datum619.root
    57034 57035 57036
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum617 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum617 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum617 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum618 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum618 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum618 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum619 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum619 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum619 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57036, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143137) =
      [(57034, 2), (57035, 2), (57036, 2)])

/-- Fully split scalar CSR row 143138, above 709231. -/
theorem row_143138 : ordinaryPi (FullData.A.row (143138 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 709231) := ⟨Elkies28.K28Z009.datum628.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143138 : Fin 149155) 709231
    Elkies28.K28Z009.datum628.translatedRoot Elkies28.K28Z009.datum629.translatedRoot Elkies28.K28Z009.datum630.translatedRoot
    Elkies28.K28Z009.datum628.exponent Elkies28.K28Z009.datum629.exponent Elkies28.K28Z009.datum630.exponent
    Elkies28.K28Z009.datum628.root Elkies28.K28Z009.datum629.root Elkies28.K28Z009.datum630.root
    57045 57046 57047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum628 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum628 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum628 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum629 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum629 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum629 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum630 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum630 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum630 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143138) =
      [(57045, 2), (57046, 2), (57047, 2)])

/-- Fully split scalar CSR row 143139, above 709237. -/
theorem row_143139 : ordinaryPi (FullData.A.row (143139 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 709237) := ⟨Elkies28.K28Z009.datum631.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143139 : Fin 149155) 709237
    Elkies28.K28Z009.datum631.translatedRoot Elkies28.K28Z009.datum632.translatedRoot Elkies28.K28Z009.datum633.translatedRoot
    Elkies28.K28Z009.datum631.exponent Elkies28.K28Z009.datum632.exponent Elkies28.K28Z009.datum633.exponent
    Elkies28.K28Z009.datum631.root Elkies28.K28Z009.datum632.root Elkies28.K28Z009.datum633.root
    57048 57049 57050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum631 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum631 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum631 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum632 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum632 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum632 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum633 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum633 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum633 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143139) =
      [(57048, 2), (57049, 2), (57050, 2)])

/-- Fully split scalar CSR row 143140, above 709283. -/
theorem row_143140 : ordinaryPi (FullData.A.row (143140 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 709283) := ⟨Elkies28.K28Z009.datum635.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143140 : Fin 149155) 709283
    Elkies28.K28Z009.datum635.translatedRoot Elkies28.K28Z009.datum636.translatedRoot Elkies28.K28Z009.datum637.translatedRoot
    Elkies28.K28Z009.datum635.exponent Elkies28.K28Z009.datum636.exponent Elkies28.K28Z009.datum637.exponent
    Elkies28.K28Z009.datum635.root Elkies28.K28Z009.datum636.root Elkies28.K28Z009.datum637.root
    57052 57053 57054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum635 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum635 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum635 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum636 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum636 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum636 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum637 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum637 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum637 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143140) =
      [(57052, 2), (57053, 2), (57054, 2)])

/-- Fully split scalar CSR row 143141, above 709469. -/
theorem row_143141 : ordinaryPi (FullData.A.row (143141 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 709469) := ⟨Elkies28.K28Z009.datum646.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143141 : Fin 149155) 709469
    Elkies28.K28Z009.datum646.translatedRoot Elkies28.K28Z009.datum647.translatedRoot Elkies28.K28Z009.datum648.translatedRoot
    Elkies28.K28Z009.datum646.exponent Elkies28.K28Z009.datum647.exponent Elkies28.K28Z009.datum648.exponent
    Elkies28.K28Z009.datum646.root Elkies28.K28Z009.datum647.root Elkies28.K28Z009.datum648.root
    57063 57064 57065
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum646 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum646 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum646 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum647 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum647 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum647 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum648 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum648 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum648 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57065, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143141) =
      [(57063, 2), (57064, 2), (57065, 2)])

/-- Fully split scalar CSR row 143142, above 709531. -/
theorem row_143142 : ordinaryPi (FullData.A.row (143142 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 709531) := ⟨Elkies28.K28Z009.datum650.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143142 : Fin 149155) 709531
    Elkies28.K28Z009.datum650.translatedRoot Elkies28.K28Z009.datum651.translatedRoot Elkies28.K28Z009.datum652.translatedRoot
    Elkies28.K28Z009.datum650.exponent Elkies28.K28Z009.datum651.exponent Elkies28.K28Z009.datum652.exponent
    Elkies28.K28Z009.datum650.root Elkies28.K28Z009.datum651.root Elkies28.K28Z009.datum652.root
    57067 57068 57069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum650 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum650 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum650 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum651 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum651 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum651 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum652 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum652 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum652 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143142) =
      [(57067, 2), (57068, 2), (57069, 2)])

/-- Fully split scalar CSR row 143143, above 709547. -/
theorem row_143143 : ordinaryPi (FullData.A.row (143143 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 709547) := ⟨Elkies28.K28Z009.datum653.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143143 : Fin 149155) 709547
    Elkies28.K28Z009.datum653.translatedRoot Elkies28.K28Z009.datum654.translatedRoot Elkies28.K28Z009.datum655.translatedRoot
    Elkies28.K28Z009.datum653.exponent Elkies28.K28Z009.datum654.exponent Elkies28.K28Z009.datum655.exponent
    Elkies28.K28Z009.datum653.root Elkies28.K28Z009.datum654.root Elkies28.K28Z009.datum655.root
    57070 57071 57072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum653 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum653 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum653 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum654 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum654 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum654 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum655 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum655 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum655 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143143) =
      [(57070, 2), (57071, 2), (57072, 2)])

/-- Fully split scalar CSR row 143144, above 709673. -/
theorem row_143144 : ordinaryPi (FullData.A.row (143144 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 709673) := ⟨Elkies28.K28Z009.datum658.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143144 : Fin 149155) 709673
    Elkies28.K28Z009.datum658.translatedRoot Elkies28.K28Z009.datum659.translatedRoot Elkies28.K28Z009.datum660.translatedRoot
    Elkies28.K28Z009.datum658.exponent Elkies28.K28Z009.datum659.exponent Elkies28.K28Z009.datum660.exponent
    Elkies28.K28Z009.datum658.root Elkies28.K28Z009.datum659.root Elkies28.K28Z009.datum660.root
    57075 57076 57077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum658 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum658 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum658 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum659 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum659 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum659 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum660 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum660 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum660 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143144) =
      [(57075, 2), (57076, 2), (57077, 2)])

/-- Fully split scalar CSR row 143145, above 709741. -/
theorem row_143145 : ordinaryPi (FullData.A.row (143145 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 709741) := ⟨Elkies28.K28Z009.datum664.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143145 : Fin 149155) 709741
    Elkies28.K28Z009.datum664.translatedRoot Elkies28.K28Z009.datum665.translatedRoot Elkies28.K28Z009.datum666.translatedRoot
    Elkies28.K28Z009.datum664.exponent Elkies28.K28Z009.datum665.exponent Elkies28.K28Z009.datum666.exponent
    Elkies28.K28Z009.datum664.root Elkies28.K28Z009.datum665.root Elkies28.K28Z009.datum666.root
    57081 57082 57083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum664 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum664 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum664 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum665 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum665 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum665 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum666 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum666 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum666 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143145) =
      [(57081, 2), (57082, 2), (57083, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
