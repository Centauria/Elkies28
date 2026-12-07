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
/-- Fully split scalar CSR row 143946, above 775309. -/
theorem row_143946 : ordinaryPi (FullData.A.row (143946 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775309) := ⟨Elkies28.K28Z014.datum469.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143946 : Fin 149155) 775309
    Elkies28.K28Z014.datum469.translatedRoot Elkies28.K28Z014.datum470.translatedRoot Elkies28.K28Z014.datum471.translatedRoot
    Elkies28.K28Z014.datum469.exponent Elkies28.K28Z014.datum470.exponent Elkies28.K28Z014.datum471.exponent
    Elkies28.K28Z014.datum469.root Elkies28.K28Z014.datum470.root Elkies28.K28Z014.datum471.root
    61886 61887 61888
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum469 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum469 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum469 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum470 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum470 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum470 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum471 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum471 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum471 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61888, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143946) =
      [(61886, 2), (61887, 2), (61888, 2)])

/-- Fully split scalar CSR row 143947, above 775361. -/
theorem row_143947 : ordinaryPi (FullData.A.row (143947 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775361) := ⟨Elkies28.K28Z014.datum474.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143947 : Fin 149155) 775361
    Elkies28.K28Z014.datum474.translatedRoot Elkies28.K28Z014.datum475.translatedRoot Elkies28.K28Z014.datum476.translatedRoot
    Elkies28.K28Z014.datum474.exponent Elkies28.K28Z014.datum475.exponent Elkies28.K28Z014.datum476.exponent
    Elkies28.K28Z014.datum474.root Elkies28.K28Z014.datum475.root Elkies28.K28Z014.datum476.root
    61891 61892 61893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum474 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum474 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum474 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum475 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum475 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum475 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum476 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum476 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum476 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143947) =
      [(61891, 2), (61892, 2), (61893, 2)])

/-- Fully split scalar CSR row 143948, above 775363. -/
theorem row_143948 : ordinaryPi (FullData.A.row (143948 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775363) := ⟨Elkies28.K28Z014.datum477.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143948 : Fin 149155) 775363
    Elkies28.K28Z014.datum477.translatedRoot Elkies28.K28Z014.datum478.translatedRoot Elkies28.K28Z014.datum479.translatedRoot
    Elkies28.K28Z014.datum477.exponent Elkies28.K28Z014.datum478.exponent Elkies28.K28Z014.datum479.exponent
    Elkies28.K28Z014.datum477.root Elkies28.K28Z014.datum478.root Elkies28.K28Z014.datum479.root
    61894 61895 61896
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum477 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum477 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum477 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum478 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum478 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum478 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum479 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum479 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum479 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61896, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143948) =
      [(61894, 2), (61895, 2), (61896, 2)])

/-- Fully split scalar CSR row 143949, above 775451. -/
theorem row_143949 : ordinaryPi (FullData.A.row (143949 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775451) := ⟨Elkies28.K28Z014.datum484.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143949 : Fin 149155) 775451
    Elkies28.K28Z014.datum484.translatedRoot Elkies28.K28Z014.datum485.translatedRoot Elkies28.K28Z014.datum486.translatedRoot
    Elkies28.K28Z014.datum484.exponent Elkies28.K28Z014.datum485.exponent Elkies28.K28Z014.datum486.exponent
    Elkies28.K28Z014.datum484.root Elkies28.K28Z014.datum485.root Elkies28.K28Z014.datum486.root
    61901 61902 61903
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum484 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum484 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum484 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum485 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum485 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum485 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum486 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum486 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum486 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61903, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143949) =
      [(61901, 2), (61902, 2), (61903, 2)])

/-- Fully split scalar CSR row 143950, above 775573. -/
theorem row_143950 : ordinaryPi (FullData.A.row (143950 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775573) := ⟨Elkies28.K28Z014.datum491.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143950 : Fin 149155) 775573
    Elkies28.K28Z014.datum491.translatedRoot Elkies28.K28Z014.datum492.translatedRoot Elkies28.K28Z014.datum493.translatedRoot
    Elkies28.K28Z014.datum491.exponent Elkies28.K28Z014.datum492.exponent Elkies28.K28Z014.datum493.exponent
    Elkies28.K28Z014.datum491.root Elkies28.K28Z014.datum492.root Elkies28.K28Z014.datum493.root
    61908 61909 61910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum491 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum491 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum491 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum492 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum492 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum492 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum493 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum493 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum493 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143950) =
      [(61908, 2), (61909, 2), (61910, 2)])

/-- Fully split scalar CSR row 143951, above 775669. -/
theorem row_143951 : ordinaryPi (FullData.A.row (143951 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775669) := ⟨Elkies28.K28Z014.datum495.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143951 : Fin 149155) 775669
    Elkies28.K28Z014.datum495.translatedRoot Elkies28.K28Z014.datum496.translatedRoot Elkies28.K28Z014.datum497.translatedRoot
    Elkies28.K28Z014.datum495.exponent Elkies28.K28Z014.datum496.exponent Elkies28.K28Z014.datum497.exponent
    Elkies28.K28Z014.datum495.root Elkies28.K28Z014.datum496.root Elkies28.K28Z014.datum497.root
    61912 61913 61914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum495 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum495 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum495 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum496 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum496 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum496 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum497 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum497 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum497 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143951) =
      [(61912, 2), (61913, 2), (61914, 2)])

/-- Fully split scalar CSR row 143952, above 775681. -/
theorem row_143952 : ordinaryPi (FullData.A.row (143952 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775681) := ⟨Elkies28.K28Z014.datum498.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143952 : Fin 149155) 775681
    Elkies28.K28Z014.datum498.translatedRoot Elkies28.K28Z014.datum499.translatedRoot Elkies28.K28Z014.datum500.translatedRoot
    Elkies28.K28Z014.datum498.exponent Elkies28.K28Z014.datum499.exponent Elkies28.K28Z014.datum500.exponent
    Elkies28.K28Z014.datum498.root Elkies28.K28Z014.datum499.root Elkies28.K28Z014.datum500.root
    61915 61916 61917
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum498 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum498 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum498 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum499 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum499 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum499 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum500 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum500 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum500 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61917, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143952) =
      [(61915, 2), (61916, 2), (61917, 2)])

/-- Fully split scalar CSR row 143953, above 775711. -/
theorem row_143953 : ordinaryPi (FullData.A.row (143953 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775711) := ⟨Elkies28.K28Z014.datum501.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143953 : Fin 149155) 775711
    Elkies28.K28Z014.datum501.translatedRoot Elkies28.K28Z014.datum502.translatedRoot Elkies28.K28Z014.datum503.translatedRoot
    Elkies28.K28Z014.datum501.exponent Elkies28.K28Z014.datum502.exponent Elkies28.K28Z014.datum503.exponent
    Elkies28.K28Z014.datum501.root Elkies28.K28Z014.datum502.root Elkies28.K28Z014.datum503.root
    61918 61919 61920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum501 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum501 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum501 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum502 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum502 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum502 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum503 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum503 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum503 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143953) =
      [(61918, 2), (61919, 2), (61920, 2)])

/-- Fully split scalar CSR row 143954, above 775777. -/
theorem row_143954 : ordinaryPi (FullData.A.row (143954 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775777) := ⟨Elkies28.K28Z014.datum508.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143954 : Fin 149155) 775777
    Elkies28.K28Z014.datum508.translatedRoot Elkies28.K28Z014.datum509.translatedRoot Elkies28.K28Z014.datum510.translatedRoot
    Elkies28.K28Z014.datum508.exponent Elkies28.K28Z014.datum509.exponent Elkies28.K28Z014.datum510.exponent
    Elkies28.K28Z014.datum508.root Elkies28.K28Z014.datum509.root Elkies28.K28Z014.datum510.root
    61925 61926 61927
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum508 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum508 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum508 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum509 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum509 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum509 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum510 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum510 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum510 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61927, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143954) =
      [(61925, 2), (61926, 2), (61927, 2)])

/-- Fully split scalar CSR row 143955, above 775861. -/
theorem row_143955 : ordinaryPi (FullData.A.row (143955 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775861) := ⟨Elkies28.K28Z014.datum515.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143955 : Fin 149155) 775861
    Elkies28.K28Z014.datum515.translatedRoot Elkies28.K28Z014.datum516.translatedRoot Elkies28.K28Z014.datum517.translatedRoot
    Elkies28.K28Z014.datum515.exponent Elkies28.K28Z014.datum516.exponent Elkies28.K28Z014.datum517.exponent
    Elkies28.K28Z014.datum515.root Elkies28.K28Z014.datum516.root Elkies28.K28Z014.datum517.root
    61932 61933 61934
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum515 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum515 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum515 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum516 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum516 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum516 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum517 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum517 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum517 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61934, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143955) =
      [(61932, 2), (61933, 2), (61934, 2)])

/-- Fully split scalar CSR row 143956, above 775889. -/
theorem row_143956 : ordinaryPi (FullData.A.row (143956 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775889) := ⟨Elkies28.K28Z014.datum519.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143956 : Fin 149155) 775889
    Elkies28.K28Z014.datum519.translatedRoot Elkies28.K28Z014.datum520.translatedRoot Elkies28.K28Z014.datum521.translatedRoot
    Elkies28.K28Z014.datum519.exponent Elkies28.K28Z014.datum520.exponent Elkies28.K28Z014.datum521.exponent
    Elkies28.K28Z014.datum519.root Elkies28.K28Z014.datum520.root Elkies28.K28Z014.datum521.root
    61936 61937 61938
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum519 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum519 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum519 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum520 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum520 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum520 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum521 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum521 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum521 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61938, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143956) =
      [(61936, 2), (61937, 2), (61938, 2)])

/-- Fully split scalar CSR row 143957, above 775919. -/
theorem row_143957 : ordinaryPi (FullData.A.row (143957 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775919) := ⟨Elkies28.K28Z014.datum522.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143957 : Fin 149155) 775919
    Elkies28.K28Z014.datum522.translatedRoot Elkies28.K28Z014.datum523.translatedRoot Elkies28.K28Z014.datum524.translatedRoot
    Elkies28.K28Z014.datum522.exponent Elkies28.K28Z014.datum523.exponent Elkies28.K28Z014.datum524.exponent
    Elkies28.K28Z014.datum522.root Elkies28.K28Z014.datum523.root Elkies28.K28Z014.datum524.root
    61939 61940 61941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum522 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum522 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum522 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum523 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum523 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum523 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum524 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum524 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum524 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143957) =
      [(61939, 2), (61940, 2), (61941, 2)])

/-- Fully split scalar CSR row 143958, above 775939. -/
theorem row_143958 : ordinaryPi (FullData.A.row (143958 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775939) := ⟨Elkies28.K28Z014.datum526.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143958 : Fin 149155) 775939
    Elkies28.K28Z014.datum526.translatedRoot Elkies28.K28Z014.datum527.translatedRoot Elkies28.K28Z014.datum528.translatedRoot
    Elkies28.K28Z014.datum526.exponent Elkies28.K28Z014.datum527.exponent Elkies28.K28Z014.datum528.exponent
    Elkies28.K28Z014.datum526.root Elkies28.K28Z014.datum527.root Elkies28.K28Z014.datum528.root
    61943 61944 61945
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum526 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum526 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum526 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum527 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum527 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum527 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum528 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum528 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum528 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61945, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143958) =
      [(61943, 2), (61944, 2), (61945, 2)])

/-- Fully split scalar CSR row 143959, above 775949. -/
theorem row_143959 : ordinaryPi (FullData.A.row (143959 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 775949) := ⟨Elkies28.K28Z014.datum529.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143959 : Fin 149155) 775949
    Elkies28.K28Z014.datum529.translatedRoot Elkies28.K28Z014.datum530.translatedRoot Elkies28.K28Z014.datum531.translatedRoot
    Elkies28.K28Z014.datum529.exponent Elkies28.K28Z014.datum530.exponent Elkies28.K28Z014.datum531.exponent
    Elkies28.K28Z014.datum529.root Elkies28.K28Z014.datum530.root Elkies28.K28Z014.datum531.root
    61946 61947 61948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum529 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum529 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum529 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum530 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum530 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum530 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum531 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum531 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum531 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143959) =
      [(61946, 2), (61947, 2), (61948, 2)])

/-- Fully split scalar CSR row 143960, above 776059. -/
theorem row_143960 : ordinaryPi (FullData.A.row (143960 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 776059) := ⟨Elkies28.K28Z014.datum536.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143960 : Fin 149155) 776059
    Elkies28.K28Z014.datum536.translatedRoot Elkies28.K28Z014.datum537.translatedRoot Elkies28.K28Z014.datum538.translatedRoot
    Elkies28.K28Z014.datum536.exponent Elkies28.K28Z014.datum537.exponent Elkies28.K28Z014.datum538.exponent
    Elkies28.K28Z014.datum536.root Elkies28.K28Z014.datum537.root Elkies28.K28Z014.datum538.root
    61953 61954 61955
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum536 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum536 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum536 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum537 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum537 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum537 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum538 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum538 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum538 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61955, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143960) =
      [(61953, 2), (61954, 2), (61955, 2)])

/-- Fully split scalar CSR row 143961, above 776143. -/
theorem row_143961 : ordinaryPi (FullData.A.row (143961 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 776143) := ⟨Elkies28.K28Z014.datum543.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143961 : Fin 149155) 776143
    Elkies28.K28Z014.datum543.translatedRoot Elkies28.K28Z014.datum544.translatedRoot Elkies28.K28Z014.datum545.translatedRoot
    Elkies28.K28Z014.datum543.exponent Elkies28.K28Z014.datum544.exponent Elkies28.K28Z014.datum545.exponent
    Elkies28.K28Z014.datum543.root Elkies28.K28Z014.datum544.root Elkies28.K28Z014.datum545.root
    61960 61961 61962
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum543 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum543 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum543 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum544 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum544 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum544 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum545 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum545 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum545 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61962, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143961) =
      [(61960, 2), (61961, 2), (61962, 2)])

/-- Fully split scalar CSR row 143962, above 776233. -/
theorem row_143962 : ordinaryPi (FullData.A.row (143962 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 776233) := ⟨Elkies28.K28Z014.datum552.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143962 : Fin 149155) 776233
    Elkies28.K28Z014.datum552.translatedRoot Elkies28.K28Z014.datum553.translatedRoot Elkies28.K28Z014.datum554.translatedRoot
    Elkies28.K28Z014.datum552.exponent Elkies28.K28Z014.datum553.exponent Elkies28.K28Z014.datum554.exponent
    Elkies28.K28Z014.datum552.root Elkies28.K28Z014.datum553.root Elkies28.K28Z014.datum554.root
    61969 61970 61971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum552 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum552 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum552 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum553 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum553 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum553 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum554 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum554 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum554 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143962) =
      [(61969, 2), (61970, 2), (61971, 2)])

/-- Fully split scalar CSR row 143963, above 776449. -/
theorem row_143963 : ordinaryPi (FullData.A.row (143963 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 776449) := ⟨Elkies28.K28Z014.datum562.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143963 : Fin 149155) 776449
    Elkies28.K28Z014.datum562.translatedRoot Elkies28.K28Z014.datum563.translatedRoot Elkies28.K28Z014.datum564.translatedRoot
    Elkies28.K28Z014.datum562.exponent Elkies28.K28Z014.datum563.exponent Elkies28.K28Z014.datum564.exponent
    Elkies28.K28Z014.datum562.root Elkies28.K28Z014.datum563.root Elkies28.K28Z014.datum564.root
    61979 61980 61981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum562 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum562 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum562 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum563 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum563 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum563 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum564 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum564 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum564 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143963) =
      [(61979, 2), (61980, 2), (61981, 2)])

/-- Fully split scalar CSR row 143964, above 776467. -/
theorem row_143964 : ordinaryPi (FullData.A.row (143964 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 776467) := ⟨Elkies28.K28Z014.datum565.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143964 : Fin 149155) 776467
    Elkies28.K28Z014.datum565.translatedRoot Elkies28.K28Z014.datum566.translatedRoot Elkies28.K28Z014.datum567.translatedRoot
    Elkies28.K28Z014.datum565.exponent Elkies28.K28Z014.datum566.exponent Elkies28.K28Z014.datum567.exponent
    Elkies28.K28Z014.datum565.root Elkies28.K28Z014.datum566.root Elkies28.K28Z014.datum567.root
    61982 61983 61984
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum565 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum565 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum565 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum566 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum566 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum566 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum567 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum567 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum567 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61984, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143964) =
      [(61982, 2), (61983, 2), (61984, 2)])

/-- Fully split scalar CSR row 143965, above 776513. -/
theorem row_143965 : ordinaryPi (FullData.A.row (143965 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 776513) := ⟨Elkies28.K28Z014.datum571.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143965 : Fin 149155) 776513
    Elkies28.K28Z014.datum571.translatedRoot Elkies28.K28Z014.datum572.translatedRoot Elkies28.K28Z014.datum573.translatedRoot
    Elkies28.K28Z014.datum571.exponent Elkies28.K28Z014.datum572.exponent Elkies28.K28Z014.datum573.exponent
    Elkies28.K28Z014.datum571.root Elkies28.K28Z014.datum572.root Elkies28.K28Z014.datum573.root
    61988 61989 61990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum571 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum571 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum571 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum572 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum572 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum572 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum573 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum573 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum573 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143965) =
      [(61988, 2), (61989, 2), (61990, 2)])

/-- Fully split scalar CSR row 143966, above 776521. -/
theorem row_143966 : ordinaryPi (FullData.A.row (143966 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 776521) := ⟨Elkies28.K28Z014.datum574.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143966 : Fin 149155) 776521
    Elkies28.K28Z014.datum574.translatedRoot Elkies28.K28Z014.datum575.translatedRoot Elkies28.K28Z014.datum576.translatedRoot
    Elkies28.K28Z014.datum574.exponent Elkies28.K28Z014.datum575.exponent Elkies28.K28Z014.datum576.exponent
    Elkies28.K28Z014.datum574.root Elkies28.K28Z014.datum575.root Elkies28.K28Z014.datum576.root
    61991 61992 61993
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum574 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum574 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum574 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum574 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum574 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum575 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum575 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum575 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum576 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum576 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum576 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61993, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143966) =
      [(61991, 2), (61992, 2), (61993, 2)])

/-- Fully split scalar CSR row 143967, above 776693. -/
theorem row_143967 : ordinaryPi (FullData.A.row (143967 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 776693) := ⟨Elkies28.K28Z014.datum582.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143967 : Fin 149155) 776693
    Elkies28.K28Z014.datum582.translatedRoot Elkies28.K28Z014.datum583.translatedRoot Elkies28.K28Z014.datum584.translatedRoot
    Elkies28.K28Z014.datum582.exponent Elkies28.K28Z014.datum583.exponent Elkies28.K28Z014.datum584.exponent
    Elkies28.K28Z014.datum582.root Elkies28.K28Z014.datum583.root Elkies28.K28Z014.datum584.root
    61999 62000 62001
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum582 ∈ Elkies28.K28C309.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum582 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum582 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum583 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum583 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum583 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum584 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum584 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum584 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62001, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143967) =
      [(61999, 2), (62000, 2), (62001, 2)])

/-- Fully split scalar CSR row 143968, above 776759. -/
theorem row_143968 : ordinaryPi (FullData.A.row (143968 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 776759) := ⟨Elkies28.K28Z014.datum587.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143968 : Fin 149155) 776759
    Elkies28.K28Z014.datum587.translatedRoot Elkies28.K28Z014.datum588.translatedRoot Elkies28.K28Z014.datum589.translatedRoot
    Elkies28.K28Z014.datum587.exponent Elkies28.K28Z014.datum588.exponent Elkies28.K28Z014.datum589.exponent
    Elkies28.K28Z014.datum587.root Elkies28.K28Z014.datum588.root Elkies28.K28Z014.datum589.root
    62004 62005 62006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum587 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum587 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum587 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum588 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum588 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum588 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum589 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum589 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum589 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143968) =
      [(62004, 2), (62005, 2), (62006, 2)])

/-- Fully split scalar CSR row 143969, above 776851. -/
theorem row_143969 : ordinaryPi (FullData.A.row (143969 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 776851) := ⟨Elkies28.K28Z014.datum592.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143969 : Fin 149155) 776851
    Elkies28.K28Z014.datum592.translatedRoot Elkies28.K28Z014.datum593.translatedRoot Elkies28.K28Z014.datum594.translatedRoot
    Elkies28.K28Z014.datum592.exponent Elkies28.K28Z014.datum593.exponent Elkies28.K28Z014.datum594.exponent
    Elkies28.K28Z014.datum592.root Elkies28.K28Z014.datum593.root Elkies28.K28Z014.datum594.root
    62009 62010 62011
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum592 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum592 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum592 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum593 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum593 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum593 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum594 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum594 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum594 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62011, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143969) =
      [(62009, 2), (62010, 2), (62011, 2)])

/-- Fully split scalar CSR row 143970, above 776869. -/
theorem row_143970 : ordinaryPi (FullData.A.row (143970 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 776869) := ⟨Elkies28.K28Z014.datum596.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143970 : Fin 149155) 776869
    Elkies28.K28Z014.datum596.translatedRoot Elkies28.K28Z014.datum597.translatedRoot Elkies28.K28Z014.datum598.translatedRoot
    Elkies28.K28Z014.datum596.exponent Elkies28.K28Z014.datum597.exponent Elkies28.K28Z014.datum598.exponent
    Elkies28.K28Z014.datum596.root Elkies28.K28Z014.datum597.root Elkies28.K28Z014.datum598.root
    62013 62014 62015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum596 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum596 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum596 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum597 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum597 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum597 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum598 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum598 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum598 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143970) =
      [(62013, 2), (62014, 2), (62015, 2)])

/-- Fully split scalar CSR row 143971, above 776969. -/
theorem row_143971 : ordinaryPi (FullData.A.row (143971 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 776969) := ⟨Elkies28.K28Z014.datum604.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143971 : Fin 149155) 776969
    Elkies28.K28Z014.datum604.translatedRoot Elkies28.K28Z014.datum605.translatedRoot Elkies28.K28Z014.datum606.translatedRoot
    Elkies28.K28Z014.datum604.exponent Elkies28.K28Z014.datum605.exponent Elkies28.K28Z014.datum606.exponent
    Elkies28.K28Z014.datum604.root Elkies28.K28Z014.datum605.root Elkies28.K28Z014.datum606.root
    62021 62022 62023
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum604 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum604 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum604 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum605 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum605 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum605 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum606 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum606 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum606 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62023, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143971) =
      [(62021, 2), (62022, 2), (62023, 2)])

/-- Fully split scalar CSR row 143972, above 776977. -/
theorem row_143972 : ordinaryPi (FullData.A.row (143972 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 776977) := ⟨Elkies28.K28Z014.datum607.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143972 : Fin 149155) 776977
    Elkies28.K28Z014.datum607.translatedRoot Elkies28.K28Z014.datum608.translatedRoot Elkies28.K28Z014.datum609.translatedRoot
    Elkies28.K28Z014.datum607.exponent Elkies28.K28Z014.datum608.exponent Elkies28.K28Z014.datum609.exponent
    Elkies28.K28Z014.datum607.root Elkies28.K28Z014.datum608.root Elkies28.K28Z014.datum609.root
    62024 62025 62026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum607 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum607 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum607 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum608 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum608 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum608 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum609 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum609 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum609 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143972) =
      [(62024, 2), (62025, 2), (62026, 2)])

/-- Fully split scalar CSR row 143973, above 777137. -/
theorem row_143973 : ordinaryPi (FullData.A.row (143973 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777137) := ⟨Elkies28.K28Z014.datum616.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143973 : Fin 149155) 777137
    Elkies28.K28Z014.datum616.translatedRoot Elkies28.K28Z014.datum617.translatedRoot Elkies28.K28Z014.datum618.translatedRoot
    Elkies28.K28Z014.datum616.exponent Elkies28.K28Z014.datum617.exponent Elkies28.K28Z014.datum618.exponent
    Elkies28.K28Z014.datum616.root Elkies28.K28Z014.datum617.root Elkies28.K28Z014.datum618.root
    62033 62034 62035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum616 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum616 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum616 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum617 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum617 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum617 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum618 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum618 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum618 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143973) =
      [(62033, 2), (62034, 2), (62035, 2)])

/-- Fully split scalar CSR row 143974, above 777143. -/
theorem row_143974 : ordinaryPi (FullData.A.row (143974 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777143) := ⟨Elkies28.K28Z014.datum619.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143974 : Fin 149155) 777143
    Elkies28.K28Z014.datum619.translatedRoot Elkies28.K28Z014.datum620.translatedRoot Elkies28.K28Z014.datum621.translatedRoot
    Elkies28.K28Z014.datum619.exponent Elkies28.K28Z014.datum620.exponent Elkies28.K28Z014.datum621.exponent
    Elkies28.K28Z014.datum619.root Elkies28.K28Z014.datum620.root Elkies28.K28Z014.datum621.root
    62036 62037 62038
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum619 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum619 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum619 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum620 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum620 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum620 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum621 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum621 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum621 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62038, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143974) =
      [(62036, 2), (62037, 2), (62038, 2)])

/-- Fully split scalar CSR row 143975, above 777187. -/
theorem row_143975 : ordinaryPi (FullData.A.row (143975 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777187) := ⟨Elkies28.K28Z014.datum625.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143975 : Fin 149155) 777187
    Elkies28.K28Z014.datum625.translatedRoot Elkies28.K28Z014.datum626.translatedRoot Elkies28.K28Z014.datum627.translatedRoot
    Elkies28.K28Z014.datum625.exponent Elkies28.K28Z014.datum626.exponent Elkies28.K28Z014.datum627.exponent
    Elkies28.K28Z014.datum625.root Elkies28.K28Z014.datum626.root Elkies28.K28Z014.datum627.root
    62042 62043 62044
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum625 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum625 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum625 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum626 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum626 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum626 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum627 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum627 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum627 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62044, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143975) =
      [(62042, 2), (62043, 2), (62044, 2)])

/-- Fully split scalar CSR row 143976, above 777191. -/
theorem row_143976 : ordinaryPi (FullData.A.row (143976 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777191) := ⟨Elkies28.K28Z014.datum628.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143976 : Fin 149155) 777191
    Elkies28.K28Z014.datum628.translatedRoot Elkies28.K28Z014.datum629.translatedRoot Elkies28.K28Z014.datum630.translatedRoot
    Elkies28.K28Z014.datum628.exponent Elkies28.K28Z014.datum629.exponent Elkies28.K28Z014.datum630.exponent
    Elkies28.K28Z014.datum628.root Elkies28.K28Z014.datum629.root Elkies28.K28Z014.datum630.root
    62045 62046 62047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum628 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum628 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum628 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum629 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum629 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum629 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum630 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum630 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum630 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143976) =
      [(62045, 2), (62046, 2), (62047, 2)])

/-- Fully split scalar CSR row 143977, above 777269. -/
theorem row_143977 : ordinaryPi (FullData.A.row (143977 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777269) := ⟨Elkies28.K28Z014.datum634.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143977 : Fin 149155) 777269
    Elkies28.K28Z014.datum634.translatedRoot Elkies28.K28Z014.datum635.translatedRoot Elkies28.K28Z014.datum636.translatedRoot
    Elkies28.K28Z014.datum634.exponent Elkies28.K28Z014.datum635.exponent Elkies28.K28Z014.datum636.exponent
    Elkies28.K28Z014.datum634.root Elkies28.K28Z014.datum635.root Elkies28.K28Z014.datum636.root
    62051 62052 62053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum634 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum634 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum634 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum635 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum635 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum635 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum636 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum636 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum636 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143977) =
      [(62051, 2), (62052, 2), (62053, 2)])

/-- Fully split scalar CSR row 143978, above 777389. -/
theorem row_143978 : ordinaryPi (FullData.A.row (143978 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777389) := ⟨Elkies28.K28Z014.datum642.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143978 : Fin 149155) 777389
    Elkies28.K28Z014.datum642.translatedRoot Elkies28.K28Z014.datum643.translatedRoot Elkies28.K28Z014.datum644.translatedRoot
    Elkies28.K28Z014.datum642.exponent Elkies28.K28Z014.datum643.exponent Elkies28.K28Z014.datum644.exponent
    Elkies28.K28Z014.datum642.root Elkies28.K28Z014.datum643.root Elkies28.K28Z014.datum644.root
    62059 62060 62061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum642 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum642 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum642 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum643 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum643 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum643 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum644 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum644 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum644 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143978) =
      [(62059, 2), (62060, 2), (62061, 2)])

/-- Fully split scalar CSR row 143979, above 777391. -/
theorem row_143979 : ordinaryPi (FullData.A.row (143979 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777391) := ⟨Elkies28.K28Z014.datum645.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143979 : Fin 149155) 777391
    Elkies28.K28Z014.datum645.translatedRoot Elkies28.K28Z014.datum646.translatedRoot Elkies28.K28Z014.datum647.translatedRoot
    Elkies28.K28Z014.datum645.exponent Elkies28.K28Z014.datum646.exponent Elkies28.K28Z014.datum647.exponent
    Elkies28.K28Z014.datum645.root Elkies28.K28Z014.datum646.root Elkies28.K28Z014.datum647.root
    62062 62063 62064
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum645 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum645 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum645 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum646 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum646 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum646 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum647 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum647 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum647 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62064, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143979) =
      [(62062, 2), (62063, 2), (62064, 2)])

/-- Fully split scalar CSR row 143980, above 777421. -/
theorem row_143980 : ordinaryPi (FullData.A.row (143980 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777421) := ⟨Elkies28.K28Z014.datum649.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143980 : Fin 149155) 777421
    Elkies28.K28Z014.datum649.translatedRoot Elkies28.K28Z014.datum650.translatedRoot Elkies28.K28Z014.datum651.translatedRoot
    Elkies28.K28Z014.datum649.exponent Elkies28.K28Z014.datum650.exponent Elkies28.K28Z014.datum651.exponent
    Elkies28.K28Z014.datum649.root Elkies28.K28Z014.datum650.root Elkies28.K28Z014.datum651.root
    62066 62067 62068
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum649 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum649 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum649 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum650 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum650 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum650 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum651 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum651 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum651 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62068, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143980) =
      [(62066, 2), (62067, 2), (62068, 2)])

/-- Fully split scalar CSR row 143981, above 777431. -/
theorem row_143981 : ordinaryPi (FullData.A.row (143981 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777431) := ⟨Elkies28.K28Z014.datum652.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143981 : Fin 149155) 777431
    Elkies28.K28Z014.datum652.translatedRoot Elkies28.K28Z014.datum653.translatedRoot Elkies28.K28Z014.datum654.translatedRoot
    Elkies28.K28Z014.datum652.exponent Elkies28.K28Z014.datum653.exponent Elkies28.K28Z014.datum654.exponent
    Elkies28.K28Z014.datum652.root Elkies28.K28Z014.datum653.root Elkies28.K28Z014.datum654.root
    62069 62070 62071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum652 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum652 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum652 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum653 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum653 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum653 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum654 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum654 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum654 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143981) =
      [(62069, 2), (62070, 2), (62071, 2)])

/-- Fully split scalar CSR row 143982, above 777641. -/
theorem row_143982 : ordinaryPi (FullData.A.row (143982 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777641) := ⟨Elkies28.K28Z014.datum663.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143982 : Fin 149155) 777641
    Elkies28.K28Z014.datum663.translatedRoot Elkies28.K28Z014.datum664.translatedRoot Elkies28.K28Z014.datum665.translatedRoot
    Elkies28.K28Z014.datum663.exponent Elkies28.K28Z014.datum664.exponent Elkies28.K28Z014.datum665.exponent
    Elkies28.K28Z014.datum663.root Elkies28.K28Z014.datum664.root Elkies28.K28Z014.datum665.root
    62080 62081 62082
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum663 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum663 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum663 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum664 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum664 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum664 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum665 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum665 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum665 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62082, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143982) =
      [(62080, 2), (62081, 2), (62082, 2)])

/-- Fully split scalar CSR row 143983, above 777683. -/
theorem row_143983 : ordinaryPi (FullData.A.row (143983 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777683) := ⟨Elkies28.K28Z014.datum668.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143983 : Fin 149155) 777683
    Elkies28.K28Z014.datum668.translatedRoot Elkies28.K28Z014.datum669.translatedRoot Elkies28.K28Z014.datum670.translatedRoot
    Elkies28.K28Z014.datum668.exponent Elkies28.K28Z014.datum669.exponent Elkies28.K28Z014.datum670.exponent
    Elkies28.K28Z014.datum668.root Elkies28.K28Z014.datum669.root Elkies28.K28Z014.datum670.root
    62085 62086 62087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum668 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum668 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum668 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum669 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum669 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum669 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum670 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum670 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum670 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143983) =
      [(62085, 2), (62086, 2), (62087, 2)])

/-- Fully split scalar CSR row 143984, above 777737. -/
theorem row_143984 : ordinaryPi (FullData.A.row (143984 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777737) := ⟨Elkies28.K28Z014.datum671.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143984 : Fin 149155) 777737
    Elkies28.K28Z014.datum671.translatedRoot Elkies28.K28Z014.datum672.translatedRoot Elkies28.K28Z014.datum673.translatedRoot
    Elkies28.K28Z014.datum671.exponent Elkies28.K28Z014.datum672.exponent Elkies28.K28Z014.datum673.exponent
    Elkies28.K28Z014.datum671.root Elkies28.K28Z014.datum672.root Elkies28.K28Z014.datum673.root
    62088 62089 62090
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum671 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum671 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum671 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum672 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum672 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum672 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum673 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum673 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum673 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62090, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143984) =
      [(62088, 2), (62089, 2), (62090, 2)])

/-- Fully split scalar CSR row 143985, above 777743. -/
theorem row_143985 : ordinaryPi (FullData.A.row (143985 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777743) := ⟨Elkies28.K28Z014.datum674.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143985 : Fin 149155) 777743
    Elkies28.K28Z014.datum674.translatedRoot Elkies28.K28Z014.datum675.translatedRoot Elkies28.K28Z014.datum676.translatedRoot
    Elkies28.K28Z014.datum674.exponent Elkies28.K28Z014.datum675.exponent Elkies28.K28Z014.datum676.exponent
    Elkies28.K28Z014.datum674.root Elkies28.K28Z014.datum675.root Elkies28.K28Z014.datum676.root
    62091 62092 62093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum674 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum674 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum674 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum675 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum675 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum675 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum676 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum676 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum676 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143985) =
      [(62091, 2), (62092, 2), (62093, 2)])

/-- Fully split scalar CSR row 143986, above 777817. -/
theorem row_143986 : ordinaryPi (FullData.A.row (143986 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777817) := ⟨Elkies28.K28Z014.datum680.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143986 : Fin 149155) 777817
    Elkies28.K28Z014.datum680.translatedRoot Elkies28.K28Z014.datum681.translatedRoot Elkies28.K28Z014.datum682.translatedRoot
    Elkies28.K28Z014.datum680.exponent Elkies28.K28Z014.datum681.exponent Elkies28.K28Z014.datum682.exponent
    Elkies28.K28Z014.datum680.root Elkies28.K28Z014.datum681.root Elkies28.K28Z014.datum682.root
    62097 62098 62099
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum680 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum680 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum680 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum681 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum681 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum681 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum682 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum682 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum682 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62099, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143986) =
      [(62097, 2), (62098, 2), (62099, 2)])

/-- Fully split scalar CSR row 143987, above 777857. -/
theorem row_143987 : ordinaryPi (FullData.A.row (143987 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777857) := ⟨Elkies28.K28Z014.datum684.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143987 : Fin 149155) 777857
    Elkies28.K28Z014.datum684.translatedRoot Elkies28.K28Z014.datum685.translatedRoot Elkies28.K28Z014.datum686.translatedRoot
    Elkies28.K28Z014.datum684.exponent Elkies28.K28Z014.datum685.exponent Elkies28.K28Z014.datum686.exponent
    Elkies28.K28Z014.datum684.root Elkies28.K28Z014.datum685.root Elkies28.K28Z014.datum686.root
    62101 62102 62103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum684 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum684 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum684 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum685 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum685 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum685 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum686 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum686 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum686 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143987) =
      [(62101, 2), (62102, 2), (62103, 2)])

/-- Fully split scalar CSR row 143988, above 777911. -/
theorem row_143988 : ordinaryPi (FullData.A.row (143988 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777911) := ⟨Elkies28.K28Z014.datum689.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143988 : Fin 149155) 777911
    Elkies28.K28Z014.datum689.translatedRoot Elkies28.K28Z014.datum690.translatedRoot Elkies28.K28Z014.datum691.translatedRoot
    Elkies28.K28Z014.datum689.exponent Elkies28.K28Z014.datum690.exponent Elkies28.K28Z014.datum691.exponent
    Elkies28.K28Z014.datum689.root Elkies28.K28Z014.datum690.root Elkies28.K28Z014.datum691.root
    62106 62107 62108
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum689 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum689 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum689 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum690 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum690 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum690 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum691 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum691 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum691 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62108, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143988) =
      [(62106, 2), (62107, 2), (62108, 2)])

/-- Fully split scalar CSR row 143989, above 777979. -/
theorem row_143989 : ordinaryPi (FullData.A.row (143989 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777979) := ⟨Elkies28.K28Z014.datum693.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143989 : Fin 149155) 777979
    Elkies28.K28Z014.datum693.translatedRoot Elkies28.K28Z014.datum694.translatedRoot Elkies28.K28Z014.datum695.translatedRoot
    Elkies28.K28Z014.datum693.exponent Elkies28.K28Z014.datum694.exponent Elkies28.K28Z014.datum695.exponent
    Elkies28.K28Z014.datum693.root Elkies28.K28Z014.datum694.root Elkies28.K28Z014.datum695.root
    62110 62111 62112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum693 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum693 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum693 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum694 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum694 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum694 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum695 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum695 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum695 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143989) =
      [(62110, 2), (62111, 2), (62112, 2)])

/-- Fully split scalar CSR row 143990, above 777989. -/
theorem row_143990 : ordinaryPi (FullData.A.row (143990 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 777989) := ⟨Elkies28.K28Z014.datum696.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143990 : Fin 149155) 777989
    Elkies28.K28Z014.datum696.translatedRoot Elkies28.K28Z014.datum697.translatedRoot Elkies28.K28Z014.datum698.translatedRoot
    Elkies28.K28Z014.datum696.exponent Elkies28.K28Z014.datum697.exponent Elkies28.K28Z014.datum698.exponent
    Elkies28.K28Z014.datum696.root Elkies28.K28Z014.datum697.root Elkies28.K28Z014.datum698.root
    62113 62114 62115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum696 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum696 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum696 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum697 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum697 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum697 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum698 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum698 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum698 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143990) =
      [(62113, 2), (62114, 2), (62115, 2)])

/-- Fully split scalar CSR row 143991, above 778049. -/
theorem row_143991 : ordinaryPi (FullData.A.row (143991 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 778049) := ⟨Elkies28.K28Z014.datum701.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143991 : Fin 149155) 778049
    Elkies28.K28Z014.datum701.translatedRoot Elkies28.K28Z014.datum702.translatedRoot Elkies28.K28Z014.datum703.translatedRoot
    Elkies28.K28Z014.datum701.exponent Elkies28.K28Z014.datum702.exponent Elkies28.K28Z014.datum703.exponent
    Elkies28.K28Z014.datum701.root Elkies28.K28Z014.datum702.root Elkies28.K28Z014.datum703.root
    62118 62119 62120
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum701 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum701 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum701 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum702 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum702 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum702 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum703 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum703 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum703 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62120, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143991) =
      [(62118, 2), (62119, 2), (62120, 2)])

/-- Fully split scalar CSR row 143992, above 778201. -/
theorem row_143992 : ordinaryPi (FullData.A.row (143992 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 778201) := ⟨Elkies28.K28Z014.datum712.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143992 : Fin 149155) 778201
    Elkies28.K28Z014.datum712.translatedRoot Elkies28.K28Z014.datum713.translatedRoot Elkies28.K28Z014.datum714.translatedRoot
    Elkies28.K28Z014.datum712.exponent Elkies28.K28Z014.datum713.exponent Elkies28.K28Z014.datum714.exponent
    Elkies28.K28Z014.datum712.root Elkies28.K28Z014.datum713.root Elkies28.K28Z014.datum714.root
    62129 62130 62131
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum712 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum712 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum712 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum713 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum713 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum713 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum714 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum714 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum714 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62131, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143992) =
      [(62129, 2), (62130, 2), (62131, 2)])

/-- Fully split scalar CSR row 143993, above 778417. -/
theorem row_143993 : ordinaryPi (FullData.A.row (143993 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 778417) := ⟨Elkies28.K28Z014.datum724.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143993 : Fin 149155) 778417
    Elkies28.K28Z014.datum724.translatedRoot Elkies28.K28Z014.datum725.translatedRoot Elkies28.K28Z014.datum726.translatedRoot
    Elkies28.K28Z014.datum724.exponent Elkies28.K28Z014.datum725.exponent Elkies28.K28Z014.datum726.exponent
    Elkies28.K28Z014.datum724.root Elkies28.K28Z014.datum725.root Elkies28.K28Z014.datum726.root
    62141 62142 62143
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum724 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum724 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum724 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum725 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum725 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum725 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum726 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum726 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum726 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62143, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143993) =
      [(62141, 2), (62142, 2), (62143, 2)])

/-- Fully split scalar CSR row 143994, above 778469. -/
theorem row_143994 : ordinaryPi (FullData.A.row (143994 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 778469) := ⟨Elkies28.K28Z014.datum728.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143994 : Fin 149155) 778469
    Elkies28.K28Z014.datum728.translatedRoot Elkies28.K28Z014.datum729.translatedRoot Elkies28.K28Z014.datum730.translatedRoot
    Elkies28.K28Z014.datum728.exponent Elkies28.K28Z014.datum729.exponent Elkies28.K28Z014.datum730.exponent
    Elkies28.K28Z014.datum728.root Elkies28.K28Z014.datum729.root Elkies28.K28Z014.datum730.root
    62145 62146 62147
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum728 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum728 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum728 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum729 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum729 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum729 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum730 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum730 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum730 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62147, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143994) =
      [(62145, 2), (62146, 2), (62147, 2)])

/-- Fully split scalar CSR row 143995, above 778511. -/
theorem row_143995 : ordinaryPi (FullData.A.row (143995 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 778511) := ⟨Elkies28.K28Z014.datum732.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143995 : Fin 149155) 778511
    Elkies28.K28Z014.datum732.translatedRoot Elkies28.K28Z014.datum733.translatedRoot Elkies28.K28Z014.datum734.translatedRoot
    Elkies28.K28Z014.datum732.exponent Elkies28.K28Z014.datum733.exponent Elkies28.K28Z014.datum734.exponent
    Elkies28.K28Z014.datum732.root Elkies28.K28Z014.datum733.root Elkies28.K28Z014.datum734.root
    62149 62150 62151
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum732 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum732 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum732 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum733 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum733 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum733 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum734 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum734 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum734 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62151, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143995) =
      [(62149, 2), (62150, 2), (62151, 2)])

/-- Fully split scalar CSR row 143996, above 778513. -/
theorem row_143996 : ordinaryPi (FullData.A.row (143996 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 778513) := ⟨Elkies28.K28Z014.datum735.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143996 : Fin 149155) 778513
    Elkies28.K28Z014.datum735.translatedRoot Elkies28.K28Z014.datum736.translatedRoot Elkies28.K28Z014.datum737.translatedRoot
    Elkies28.K28Z014.datum735.exponent Elkies28.K28Z014.datum736.exponent Elkies28.K28Z014.datum737.exponent
    Elkies28.K28Z014.datum735.root Elkies28.K28Z014.datum736.root Elkies28.K28Z014.datum737.root
    62152 62153 62154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum735 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum735 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum735 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum736 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum736 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum736 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum737 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum737 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum737 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143996) =
      [(62152, 2), (62153, 2), (62154, 2)])

/-- Fully split scalar CSR row 143997, above 778579. -/
theorem row_143997 : ordinaryPi (FullData.A.row (143997 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 778579) := ⟨Elkies28.K28Z014.datum742.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143997 : Fin 149155) 778579
    Elkies28.K28Z014.datum742.translatedRoot Elkies28.K28Z014.datum743.translatedRoot Elkies28.K28Z014.datum744.translatedRoot
    Elkies28.K28Z014.datum742.exponent Elkies28.K28Z014.datum743.exponent Elkies28.K28Z014.datum744.exponent
    Elkies28.K28Z014.datum742.root Elkies28.K28Z014.datum743.root Elkies28.K28Z014.datum744.root
    62159 62160 62161
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum742 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum742 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum742 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum743 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum743 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum743 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum744 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum744 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum744 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62161, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143997) =
      [(62159, 2), (62160, 2), (62161, 2)])

/-- Fully split scalar CSR row 143998, above 778717. -/
theorem row_143998 : ordinaryPi (FullData.A.row (143998 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 778717) := ⟨Elkies28.K28Z014.datum751.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143998 : Fin 149155) 778717
    Elkies28.K28Z014.datum751.translatedRoot Elkies28.K28Z014.datum752.translatedRoot Elkies28.K28Z014.datum753.translatedRoot
    Elkies28.K28Z014.datum751.exponent Elkies28.K28Z014.datum752.exponent Elkies28.K28Z014.datum753.exponent
    Elkies28.K28Z014.datum751.root Elkies28.K28Z014.datum752.root Elkies28.K28Z014.datum753.root
    62168 62169 62170
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum751 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum751 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum751 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum752 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum752 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum752 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum753 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum753 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum753 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62170, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143998) =
      [(62168, 2), (62169, 2), (62170, 2)])

/-- Fully split scalar CSR row 143999, above 778763. -/
theorem row_143999 : ordinaryPi (FullData.A.row (143999 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 778763) := ⟨Elkies28.K28Z014.datum755.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143999 : Fin 149155) 778763
    Elkies28.K28Z014.datum755.translatedRoot Elkies28.K28Z014.datum756.translatedRoot Elkies28.K28Z014.datum757.translatedRoot
    Elkies28.K28Z014.datum755.exponent Elkies28.K28Z014.datum756.exponent Elkies28.K28Z014.datum757.exponent
    Elkies28.K28Z014.datum755.root Elkies28.K28Z014.datum756.root Elkies28.K28Z014.datum757.root
    62172 62173 62174
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum755 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum755 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum755 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum756 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum756 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum756 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum757 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum757 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum757 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62174, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143999) =
      [(62172, 2), (62173, 2), (62174, 2)])

/-- Fully split scalar CSR row 144000, above 778793. -/
theorem row_144000 : ordinaryPi (FullData.A.row (144000 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 778793) := ⟨Elkies28.K28Z014.datum760.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144000 : Fin 149155) 778793
    Elkies28.K28Z014.datum760.translatedRoot Elkies28.K28Z014.datum761.translatedRoot Elkies28.K28Z014.datum762.translatedRoot
    Elkies28.K28Z014.datum760.exponent Elkies28.K28Z014.datum761.exponent Elkies28.K28Z014.datum762.exponent
    Elkies28.K28Z014.datum760.root Elkies28.K28Z014.datum761.root Elkies28.K28Z014.datum762.root
    62177 62178 62179
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum760 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum760 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum760 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum761 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum761 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum761 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum762 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum762 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum762 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62179, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144000) =
      [(62177, 2), (62178, 2), (62179, 2)])

/-- Fully split scalar CSR row 144001, above 778847. -/
theorem row_144001 : ordinaryPi (FullData.A.row (144001 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 778847) := ⟨Elkies28.K28Z014.datum763.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144001 : Fin 149155) 778847
    Elkies28.K28Z014.datum763.translatedRoot Elkies28.K28Z014.datum764.translatedRoot Elkies28.K28Z014.datum765.translatedRoot
    Elkies28.K28Z014.datum763.exponent Elkies28.K28Z014.datum764.exponent Elkies28.K28Z014.datum765.exponent
    Elkies28.K28Z014.datum763.root Elkies28.K28Z014.datum764.root Elkies28.K28Z014.datum765.root
    62180 62181 62182
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum763 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum763 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum763 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum764 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum764 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum764 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum765 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum765 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum765 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62182, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144001) =
      [(62180, 2), (62181, 2), (62182, 2)])

/-- Fully split scalar CSR row 144002, above 778963. -/
theorem row_144002 : ordinaryPi (FullData.A.row (144002 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 778963) := ⟨Elkies28.K28Z014.datum770.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144002 : Fin 149155) 778963
    Elkies28.K28Z014.datum770.translatedRoot Elkies28.K28Z014.datum771.translatedRoot Elkies28.K28Z014.datum772.translatedRoot
    Elkies28.K28Z014.datum770.exponent Elkies28.K28Z014.datum771.exponent Elkies28.K28Z014.datum772.exponent
    Elkies28.K28Z014.datum770.root Elkies28.K28Z014.datum771.root Elkies28.K28Z014.datum772.root
    62187 62188 62189
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum770 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum770 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum770 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum771 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum771 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum771 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum772 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum772 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum772 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62189, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144002) =
      [(62187, 2), (62188, 2), (62189, 2)])

/-- Fully split scalar CSR row 144003, above 779101. -/
theorem row_144003 : ordinaryPi (FullData.A.row (144003 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 779101) := ⟨Elkies28.K28Z014.datum779.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144003 : Fin 149155) 779101
    Elkies28.K28Z014.datum779.translatedRoot Elkies28.K28Z014.datum780.translatedRoot Elkies28.K28Z014.datum781.translatedRoot
    Elkies28.K28Z014.datum779.exponent Elkies28.K28Z014.datum780.exponent Elkies28.K28Z014.datum781.exponent
    Elkies28.K28Z014.datum779.root Elkies28.K28Z014.datum780.root Elkies28.K28Z014.datum781.root
    62196 62197 62198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum779 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum779 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum779 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum780 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum780 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum780 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum781 ∈ Elkies28.K28C310.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum781 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum781 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144003) =
      [(62196, 2), (62197, 2), (62198, 2)])

/-- Fully split scalar CSR row 144004, above 779329. -/
theorem row_144004 : ordinaryPi (FullData.A.row (144004 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 779329) := ⟨Elkies28.K28Z014.datum787.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144004 : Fin 149155) 779329
    Elkies28.K28Z014.datum787.translatedRoot Elkies28.K28Z014.datum788.translatedRoot Elkies28.K28Z014.datum789.translatedRoot
    Elkies28.K28Z014.datum787.exponent Elkies28.K28Z014.datum788.exponent Elkies28.K28Z014.datum789.exponent
    Elkies28.K28Z014.datum787.root Elkies28.K28Z014.datum788.root Elkies28.K28Z014.datum789.root
    62204 62205 62206
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum787 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum787 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum787 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum788 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum788 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum788 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum789 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum789 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum789 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62206, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144004) =
      [(62204, 2), (62205, 2), (62206, 2)])

/-- Fully split scalar CSR row 144005, above 779351. -/
theorem row_144005 : ordinaryPi (FullData.A.row (144005 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 779351) := ⟨Elkies28.K28Z014.datum792.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144005 : Fin 149155) 779351
    Elkies28.K28Z014.datum792.translatedRoot Elkies28.K28Z014.datum793.translatedRoot Elkies28.K28Z014.datum794.translatedRoot
    Elkies28.K28Z014.datum792.exponent Elkies28.K28Z014.datum793.exponent Elkies28.K28Z014.datum794.exponent
    Elkies28.K28Z014.datum792.root Elkies28.K28Z014.datum793.root Elkies28.K28Z014.datum794.root
    62209 62210 62211
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum792 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum792 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum792 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum793 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum793 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum793 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum794 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum794 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum794 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62211, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144005) =
      [(62209, 2), (62210, 2), (62211, 2)])

/-- Fully split scalar CSR row 144006, above 779561. -/
theorem row_144006 : ordinaryPi (FullData.A.row (144006 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 779561) := ⟨Elkies28.K28Z014.datum800.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144006 : Fin 149155) 779561
    Elkies28.K28Z014.datum800.translatedRoot Elkies28.K28Z014.datum801.translatedRoot Elkies28.K28Z014.datum802.translatedRoot
    Elkies28.K28Z014.datum800.exponent Elkies28.K28Z014.datum801.exponent Elkies28.K28Z014.datum802.exponent
    Elkies28.K28Z014.datum800.root Elkies28.K28Z014.datum801.root Elkies28.K28Z014.datum802.root
    62217 62218 62219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum800 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum800 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum800 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum801 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum801 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum801 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum802 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum802 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum802 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144006) =
      [(62217, 2), (62218, 2), (62219, 2)])

/-- Fully split scalar CSR row 144007, above 779579. -/
theorem row_144007 : ordinaryPi (FullData.A.row (144007 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 779579) := ⟨Elkies28.K28Z014.datum805.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144007 : Fin 149155) 779579
    Elkies28.K28Z014.datum805.translatedRoot Elkies28.K28Z014.datum806.translatedRoot Elkies28.K28Z014.datum807.translatedRoot
    Elkies28.K28Z014.datum805.exponent Elkies28.K28Z014.datum806.exponent Elkies28.K28Z014.datum807.exponent
    Elkies28.K28Z014.datum805.root Elkies28.K28Z014.datum806.root Elkies28.K28Z014.datum807.root
    62222 62223 62224
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum805 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum805 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum805 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum806 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum806 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum806 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum807 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum807 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum807 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62224, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144007) =
      [(62222, 2), (62223, 2), (62224, 2)])

/-- Fully split scalar CSR row 144008, above 779591. -/
theorem row_144008 : ordinaryPi (FullData.A.row (144008 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 779591) := ⟨Elkies28.K28Z014.datum808.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144008 : Fin 149155) 779591
    Elkies28.K28Z014.datum808.translatedRoot Elkies28.K28Z014.datum809.translatedRoot Elkies28.K28Z014.datum810.translatedRoot
    Elkies28.K28Z014.datum808.exponent Elkies28.K28Z014.datum809.exponent Elkies28.K28Z014.datum810.exponent
    Elkies28.K28Z014.datum808.root Elkies28.K28Z014.datum809.root Elkies28.K28Z014.datum810.root
    62225 62226 62227
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum808 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum808 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum808 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum809 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum809 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum809 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum810 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum810 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum810 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62227, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144008) =
      [(62225, 2), (62226, 2), (62227, 2)])

/-- Fully split scalar CSR row 144009, above 779599. -/
theorem row_144009 : ordinaryPi (FullData.A.row (144009 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 779599) := ⟨Elkies28.K28Z014.datum811.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144009 : Fin 149155) 779599
    Elkies28.K28Z014.datum811.translatedRoot Elkies28.K28Z014.datum812.translatedRoot Elkies28.K28Z014.datum813.translatedRoot
    Elkies28.K28Z014.datum811.exponent Elkies28.K28Z014.datum812.exponent Elkies28.K28Z014.datum813.exponent
    Elkies28.K28Z014.datum811.root Elkies28.K28Z014.datum812.root Elkies28.K28Z014.datum813.root
    62228 62229 62230
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum811 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum811 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum811 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum812 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum812 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum812 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum813 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum813 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum813 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62230, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144009) =
      [(62228, 2), (62229, 2), (62230, 2)])

/-- Fully split scalar CSR row 144010, above 779621. -/
theorem row_144010 : ordinaryPi (FullData.A.row (144010 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 779621) := ⟨Elkies28.K28Z014.datum815.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144010 : Fin 149155) 779621
    Elkies28.K28Z014.datum815.translatedRoot Elkies28.K28Z014.datum816.translatedRoot Elkies28.K28Z014.datum817.translatedRoot
    Elkies28.K28Z014.datum815.exponent Elkies28.K28Z014.datum816.exponent Elkies28.K28Z014.datum817.exponent
    Elkies28.K28Z014.datum815.root Elkies28.K28Z014.datum816.root Elkies28.K28Z014.datum817.root
    62232 62233 62234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum815 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum815 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum815 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum816 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum816 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum816 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum817 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum817 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum817 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144010) =
      [(62232, 2), (62233, 2), (62234, 2)])

/-- Fully split scalar CSR row 144011, above 779659. -/
theorem row_144011 : ordinaryPi (FullData.A.row (144011 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 779659) := ⟨Elkies28.K28Z014.datum819.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144011 : Fin 149155) 779659
    Elkies28.K28Z014.datum819.translatedRoot Elkies28.K28Z014.datum820.translatedRoot Elkies28.K28Z014.datum821.translatedRoot
    Elkies28.K28Z014.datum819.exponent Elkies28.K28Z014.datum820.exponent Elkies28.K28Z014.datum821.exponent
    Elkies28.K28Z014.datum819.root Elkies28.K28Z014.datum820.root Elkies28.K28Z014.datum821.root
    62236 62237 62238
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum819 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum819 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum819 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum820 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum820 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum820 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum821 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum821 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum821 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62238, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144011) =
      [(62236, 2), (62237, 2), (62238, 2)])

/-- Fully split scalar CSR row 144012, above 779761. -/
theorem row_144012 : ordinaryPi (FullData.A.row (144012 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 779761) := ⟨Elkies28.K28Z014.datum826.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144012 : Fin 149155) 779761
    Elkies28.K28Z014.datum826.translatedRoot Elkies28.K28Z014.datum827.translatedRoot Elkies28.K28Z014.datum828.translatedRoot
    Elkies28.K28Z014.datum826.exponent Elkies28.K28Z014.datum827.exponent Elkies28.K28Z014.datum828.exponent
    Elkies28.K28Z014.datum826.root Elkies28.K28Z014.datum827.root Elkies28.K28Z014.datum828.root
    62243 62244 62245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum826 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum826 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum826 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum827 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum827 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum827 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum828 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum828 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum828 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144012) =
      [(62243, 2), (62244, 2), (62245, 2)])

/-- Fully split scalar CSR row 144013, above 779791. -/
theorem row_144013 : ordinaryPi (FullData.A.row (144013 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 779791) := ⟨Elkies28.K28Z014.datum830.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144013 : Fin 149155) 779791
    Elkies28.K28Z014.datum830.translatedRoot Elkies28.K28Z014.datum831.translatedRoot Elkies28.K28Z014.datum832.translatedRoot
    Elkies28.K28Z014.datum830.exponent Elkies28.K28Z014.datum831.exponent Elkies28.K28Z014.datum832.exponent
    Elkies28.K28Z014.datum830.root Elkies28.K28Z014.datum831.root Elkies28.K28Z014.datum832.root
    62247 62248 62249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum830 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum830 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum830 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum831 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum831 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum831 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum832 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum832 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum832 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144013) =
      [(62247, 2), (62248, 2), (62249, 2)])

/-- Fully split scalar CSR row 144014, above 779827. -/
theorem row_144014 : ordinaryPi (FullData.A.row (144014 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 779827) := ⟨Elkies28.K28Z014.datum834.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144014 : Fin 149155) 779827
    Elkies28.K28Z014.datum834.translatedRoot Elkies28.K28Z014.datum835.translatedRoot Elkies28.K28Z014.datum836.translatedRoot
    Elkies28.K28Z014.datum834.exponent Elkies28.K28Z014.datum835.exponent Elkies28.K28Z014.datum836.exponent
    Elkies28.K28Z014.datum834.root Elkies28.K28Z014.datum835.root Elkies28.K28Z014.datum836.root
    62251 62252 62253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum834 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum834 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum834 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum835 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum835 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum835 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum836 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum836 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum836 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144014) =
      [(62251, 2), (62252, 2), (62253, 2)])

/-- Fully split scalar CSR row 144015, above 779887. -/
theorem row_144015 : ordinaryPi (FullData.A.row (144015 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 779887) := ⟨Elkies28.K28Z014.datum840.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144015 : Fin 149155) 779887
    Elkies28.K28Z014.datum840.translatedRoot Elkies28.K28Z014.datum841.translatedRoot Elkies28.K28Z014.datum842.translatedRoot
    Elkies28.K28Z014.datum840.exponent Elkies28.K28Z014.datum841.exponent Elkies28.K28Z014.datum842.exponent
    Elkies28.K28Z014.datum840.root Elkies28.K28Z014.datum841.root Elkies28.K28Z014.datum842.root
    62257 62258 62259
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum840 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum840 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum840 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum841 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum841 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum841 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum842 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum842 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum842 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62259, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144015) =
      [(62257, 2), (62258, 2), (62259, 2)])

/-- Fully split scalar CSR row 144016, above 780163. -/
theorem row_144016 : ordinaryPi (FullData.A.row (144016 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 780163) := ⟨Elkies28.K28Z014.datum856.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144016 : Fin 149155) 780163
    Elkies28.K28Z014.datum856.translatedRoot Elkies28.K28Z014.datum857.translatedRoot Elkies28.K28Z014.datum858.translatedRoot
    Elkies28.K28Z014.datum856.exponent Elkies28.K28Z014.datum857.exponent Elkies28.K28Z014.datum858.exponent
    Elkies28.K28Z014.datum856.root Elkies28.K28Z014.datum857.root Elkies28.K28Z014.datum858.root
    62273 62274 62275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum856 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum856 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum856 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum857 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum857 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum857 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum858 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum858 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum858 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144016) =
      [(62273, 2), (62274, 2), (62275, 2)])

/-- Fully split scalar CSR row 144017, above 780173. -/
theorem row_144017 : ordinaryPi (FullData.A.row (144017 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 780173) := ⟨Elkies28.K28Z014.datum859.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144017 : Fin 149155) 780173
    Elkies28.K28Z014.datum859.translatedRoot Elkies28.K28Z014.datum860.translatedRoot Elkies28.K28Z014.datum861.translatedRoot
    Elkies28.K28Z014.datum859.exponent Elkies28.K28Z014.datum860.exponent Elkies28.K28Z014.datum861.exponent
    Elkies28.K28Z014.datum859.root Elkies28.K28Z014.datum860.root Elkies28.K28Z014.datum861.root
    62276 62277 62278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum859 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum859 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum859 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum860 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum860 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum860 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum861 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum861 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum861 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144017) =
      [(62276, 2), (62277, 2), (62278, 2)])

/-- Fully split scalar CSR row 144018, above 780343. -/
theorem row_144018 : ordinaryPi (FullData.A.row (144018 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 780343) := ⟨Elkies28.K28Z014.datum869.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144018 : Fin 149155) 780343
    Elkies28.K28Z014.datum869.translatedRoot Elkies28.K28Z014.datum870.translatedRoot Elkies28.K28Z014.datum871.translatedRoot
    Elkies28.K28Z014.datum869.exponent Elkies28.K28Z014.datum870.exponent Elkies28.K28Z014.datum871.exponent
    Elkies28.K28Z014.datum869.root Elkies28.K28Z014.datum870.root Elkies28.K28Z014.datum871.root
    62286 62287 62288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum869 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum869 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum869 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum870 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum870 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum870 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum871 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum871 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum871 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144018) =
      [(62286, 2), (62287, 2), (62288, 2)])

/-- Fully split scalar CSR row 144019, above 780389. -/
theorem row_144019 : ordinaryPi (FullData.A.row (144019 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 780389) := ⟨Elkies28.K28Z014.datum876.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144019 : Fin 149155) 780389
    Elkies28.K28Z014.datum876.translatedRoot Elkies28.K28Z014.datum877.translatedRoot Elkies28.K28Z014.datum878.translatedRoot
    Elkies28.K28Z014.datum876.exponent Elkies28.K28Z014.datum877.exponent Elkies28.K28Z014.datum878.exponent
    Elkies28.K28Z014.datum876.root Elkies28.K28Z014.datum877.root Elkies28.K28Z014.datum878.root
    62293 62294 62295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum876 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum876 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum876 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum877 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum877 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum877 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum878 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum878 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum878 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144019) =
      [(62293, 2), (62294, 2), (62295, 2)])

/-- Fully split scalar CSR row 144020, above 780433. -/
theorem row_144020 : ordinaryPi (FullData.A.row (144020 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 780433) := ⟨Elkies28.K28Z014.datum880.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144020 : Fin 149155) 780433
    Elkies28.K28Z014.datum880.translatedRoot Elkies28.K28Z014.datum881.translatedRoot Elkies28.K28Z014.datum882.translatedRoot
    Elkies28.K28Z014.datum880.exponent Elkies28.K28Z014.datum881.exponent Elkies28.K28Z014.datum882.exponent
    Elkies28.K28Z014.datum880.root Elkies28.K28Z014.datum881.root Elkies28.K28Z014.datum882.root
    62297 62298 62299
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum880 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum880 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum880 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum881 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum881 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum881 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum882 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum882 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum882 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62299, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144020) =
      [(62297, 2), (62298, 2), (62299, 2)])

/-- Fully split scalar CSR row 144021, above 780671. -/
theorem row_144021 : ordinaryPi (FullData.A.row (144021 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 780671) := ⟨Elkies28.K28Z014.datum889.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144021 : Fin 149155) 780671
    Elkies28.K28Z014.datum889.translatedRoot Elkies28.K28Z014.datum890.translatedRoot Elkies28.K28Z014.datum891.translatedRoot
    Elkies28.K28Z014.datum889.exponent Elkies28.K28Z014.datum890.exponent Elkies28.K28Z014.datum891.exponent
    Elkies28.K28Z014.datum889.root Elkies28.K28Z014.datum890.root Elkies28.K28Z014.datum891.root
    62306 62307 62308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum889 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum889 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum889 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum890 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum890 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum890 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum891 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum891 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum891 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144021) =
      [(62306, 2), (62307, 2), (62308, 2)])

/-- Fully split scalar CSR row 144022, above 780679. -/
theorem row_144022 : ordinaryPi (FullData.A.row (144022 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 780679) := ⟨Elkies28.K28Z014.datum892.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144022 : Fin 149155) 780679
    Elkies28.K28Z014.datum892.translatedRoot Elkies28.K28Z014.datum893.translatedRoot Elkies28.K28Z014.datum894.translatedRoot
    Elkies28.K28Z014.datum892.exponent Elkies28.K28Z014.datum893.exponent Elkies28.K28Z014.datum894.exponent
    Elkies28.K28Z014.datum892.root Elkies28.K28Z014.datum893.root Elkies28.K28Z014.datum894.root
    62309 62310 62311
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum892 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum892 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum892 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum893 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum893 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum893 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum894 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum894 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum894 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62311, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144022) =
      [(62309, 2), (62310, 2), (62311, 2)])

/-- Fully split scalar CSR row 144023, above 780853. -/
theorem row_144023 : ordinaryPi (FullData.A.row (144023 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 780853) := ⟨Elkies28.K28Z014.datum904.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144023 : Fin 149155) 780853
    Elkies28.K28Z014.datum904.translatedRoot Elkies28.K28Z014.datum905.translatedRoot Elkies28.K28Z014.datum906.translatedRoot
    Elkies28.K28Z014.datum904.exponent Elkies28.K28Z014.datum905.exponent Elkies28.K28Z014.datum906.exponent
    Elkies28.K28Z014.datum904.root Elkies28.K28Z014.datum905.root Elkies28.K28Z014.datum906.root
    62321 62322 62323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum904 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum904 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum904 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum905 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum905 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum905 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum906 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum906 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum906 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144023) =
      [(62321, 2), (62322, 2), (62323, 2)])

/-- Fully split scalar CSR row 144024, above 780917. -/
theorem row_144024 : ordinaryPi (FullData.A.row (144024 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 780917) := ⟨Elkies28.K28Z014.datum909.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144024 : Fin 149155) 780917
    Elkies28.K28Z014.datum909.translatedRoot Elkies28.K28Z014.datum910.translatedRoot Elkies28.K28Z014.datum911.translatedRoot
    Elkies28.K28Z014.datum909.exponent Elkies28.K28Z014.datum910.exponent Elkies28.K28Z014.datum911.exponent
    Elkies28.K28Z014.datum909.root Elkies28.K28Z014.datum910.root Elkies28.K28Z014.datum911.root
    62326 62327 62328
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum909 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum909 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum909 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum910 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum910 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum910 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum911 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum911 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum911 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62328, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144024) =
      [(62326, 2), (62327, 2), (62328, 2)])

/-- Fully split scalar CSR row 144025, above 781003. -/
theorem row_144025 : ordinaryPi (FullData.A.row (144025 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781003) := ⟨Elkies28.K28Z014.datum915.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144025 : Fin 149155) 781003
    Elkies28.K28Z014.datum915.translatedRoot Elkies28.K28Z014.datum916.translatedRoot Elkies28.K28Z014.datum917.translatedRoot
    Elkies28.K28Z014.datum915.exponent Elkies28.K28Z014.datum916.exponent Elkies28.K28Z014.datum917.exponent
    Elkies28.K28Z014.datum915.root Elkies28.K28Z014.datum916.root Elkies28.K28Z014.datum917.root
    62332 62333 62334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum915 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum915 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum915 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum916 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum916 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum916 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum917 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum917 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum917 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144025) =
      [(62332, 2), (62333, 2), (62334, 2)])

/-- Fully split scalar CSR row 144026, above 781111. -/
theorem row_144026 : ordinaryPi (FullData.A.row (144026 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781111) := ⟨Elkies28.K28Z014.datum922.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144026 : Fin 149155) 781111
    Elkies28.K28Z014.datum922.translatedRoot Elkies28.K28Z014.datum923.translatedRoot Elkies28.K28Z014.datum924.translatedRoot
    Elkies28.K28Z014.datum922.exponent Elkies28.K28Z014.datum923.exponent Elkies28.K28Z014.datum924.exponent
    Elkies28.K28Z014.datum922.root Elkies28.K28Z014.datum923.root Elkies28.K28Z014.datum924.root
    62339 62340 62341
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum922 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum922 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum922 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum923 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum923 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum923 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum924 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum924 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum924 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62341, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144026) =
      [(62339, 2), (62340, 2), (62341, 2)])

/-- Fully split scalar CSR row 144027, above 781127. -/
theorem row_144027 : ordinaryPi (FullData.A.row (144027 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781127) := ⟨Elkies28.K28Z014.datum925.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144027 : Fin 149155) 781127
    Elkies28.K28Z014.datum925.translatedRoot Elkies28.K28Z014.datum926.translatedRoot Elkies28.K28Z014.datum927.translatedRoot
    Elkies28.K28Z014.datum925.exponent Elkies28.K28Z014.datum926.exponent Elkies28.K28Z014.datum927.exponent
    Elkies28.K28Z014.datum925.root Elkies28.K28Z014.datum926.root Elkies28.K28Z014.datum927.root
    62342 62343 62344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum925 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum925 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum925 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum926 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum926 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum926 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum927 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum927 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum927 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144027) =
      [(62342, 2), (62343, 2), (62344, 2)])

/-- Fully split scalar CSR row 144028, above 781139. -/
theorem row_144028 : ordinaryPi (FullData.A.row (144028 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781139) := ⟨Elkies28.K28Z014.datum929.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144028 : Fin 149155) 781139
    Elkies28.K28Z014.datum929.translatedRoot Elkies28.K28Z014.datum930.translatedRoot Elkies28.K28Z014.datum931.translatedRoot
    Elkies28.K28Z014.datum929.exponent Elkies28.K28Z014.datum930.exponent Elkies28.K28Z014.datum931.exponent
    Elkies28.K28Z014.datum929.root Elkies28.K28Z014.datum930.root Elkies28.K28Z014.datum931.root
    62346 62347 62348
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum929 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum929 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum929 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum930 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum930 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum930 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum931 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum931 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum931 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62348, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144028) =
      [(62346, 2), (62347, 2), (62348, 2)])

/-- Fully split scalar CSR row 144029, above 781163. -/
theorem row_144029 : ordinaryPi (FullData.A.row (144029 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781163) := ⟨Elkies28.K28Z014.datum932.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144029 : Fin 149155) 781163
    Elkies28.K28Z014.datum932.translatedRoot Elkies28.K28Z014.datum933.translatedRoot Elkies28.K28Z014.datum934.translatedRoot
    Elkies28.K28Z014.datum932.exponent Elkies28.K28Z014.datum933.exponent Elkies28.K28Z014.datum934.exponent
    Elkies28.K28Z014.datum932.root Elkies28.K28Z014.datum933.root Elkies28.K28Z014.datum934.root
    62349 62350 62351
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum932 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum932 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum932 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum933 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum933 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum933 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum934 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum934 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum934 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62351, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144029) =
      [(62349, 2), (62350, 2), (62351, 2)])

/-- Fully split scalar CSR row 144030, above 781199. -/
theorem row_144030 : ordinaryPi (FullData.A.row (144030 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781199) := ⟨Elkies28.K28Z014.datum936.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144030 : Fin 149155) 781199
    Elkies28.K28Z014.datum936.translatedRoot Elkies28.K28Z014.datum937.translatedRoot Elkies28.K28Z014.datum938.translatedRoot
    Elkies28.K28Z014.datum936.exponent Elkies28.K28Z014.datum937.exponent Elkies28.K28Z014.datum938.exponent
    Elkies28.K28Z014.datum936.root Elkies28.K28Z014.datum937.root Elkies28.K28Z014.datum938.root
    62353 62354 62355
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum936 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum936 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum936 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum937 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum937 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum937 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum938 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum938 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum938 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62355, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144030) =
      [(62353, 2), (62354, 2), (62355, 2)])

/-- Fully split scalar CSR row 144031, above 781211. -/
theorem row_144031 : ordinaryPi (FullData.A.row (144031 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781211) := ⟨Elkies28.K28Z014.datum939.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144031 : Fin 149155) 781211
    Elkies28.K28Z014.datum939.translatedRoot Elkies28.K28Z014.datum940.translatedRoot Elkies28.K28Z014.datum941.translatedRoot
    Elkies28.K28Z014.datum939.exponent Elkies28.K28Z014.datum940.exponent Elkies28.K28Z014.datum941.exponent
    Elkies28.K28Z014.datum939.root Elkies28.K28Z014.datum940.root Elkies28.K28Z014.datum941.root
    62356 62357 62358
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum939 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum939 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum939 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum940 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum940 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum940 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum941 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum941 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum941 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62358, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144031) =
      [(62356, 2), (62357, 2), (62358, 2)])

/-- Fully split scalar CSR row 144032, above 781409. -/
theorem row_144032 : ordinaryPi (FullData.A.row (144032 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781409) := ⟨Elkies28.K28Z014.datum952.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144032 : Fin 149155) 781409
    Elkies28.K28Z014.datum952.translatedRoot Elkies28.K28Z014.datum953.translatedRoot Elkies28.K28Z014.datum954.translatedRoot
    Elkies28.K28Z014.datum952.exponent Elkies28.K28Z014.datum953.exponent Elkies28.K28Z014.datum954.exponent
    Elkies28.K28Z014.datum952.root Elkies28.K28Z014.datum953.root Elkies28.K28Z014.datum954.root
    62369 62370 62371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum952 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum952 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum952 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum953 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum953 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum953 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum954 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum954 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum954 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144032) =
      [(62369, 2), (62370, 2), (62371, 2)])

/-- Fully split scalar CSR row 144033, above 781433. -/
theorem row_144033 : ordinaryPi (FullData.A.row (144033 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781433) := ⟨Elkies28.K28Z014.datum957.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144033 : Fin 149155) 781433
    Elkies28.K28Z014.datum957.translatedRoot Elkies28.K28Z014.datum958.translatedRoot Elkies28.K28Z014.datum959.translatedRoot
    Elkies28.K28Z014.datum957.exponent Elkies28.K28Z014.datum958.exponent Elkies28.K28Z014.datum959.exponent
    Elkies28.K28Z014.datum957.root Elkies28.K28Z014.datum958.root Elkies28.K28Z014.datum959.root
    62374 62375 62376
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum957 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum957 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum957 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum958 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum958 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum958 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum959 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum959 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum959 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62376, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144033) =
      [(62374, 2), (62375, 2), (62376, 2)])

/-- Fully split scalar CSR row 144034, above 781453. -/
theorem row_144034 : ordinaryPi (FullData.A.row (144034 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781453) := ⟨Elkies28.K28Z014.datum960.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144034 : Fin 149155) 781453
    Elkies28.K28Z014.datum960.translatedRoot Elkies28.K28Z014.datum961.translatedRoot Elkies28.K28Z014.datum962.translatedRoot
    Elkies28.K28Z014.datum960.exponent Elkies28.K28Z014.datum961.exponent Elkies28.K28Z014.datum962.exponent
    Elkies28.K28Z014.datum960.root Elkies28.K28Z014.datum961.root Elkies28.K28Z014.datum962.root
    62377 62378 62379
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum960 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum960 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum960 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum961 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum961 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum961 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum962 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum962 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum962 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62379, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144034) =
      [(62377, 2), (62378, 2), (62379, 2)])

/-- Fully split scalar CSR row 144035, above 781559. -/
theorem row_144035 : ordinaryPi (FullData.A.row (144035 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781559) := ⟨Elkies28.K28Z014.datum968.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144035 : Fin 149155) 781559
    Elkies28.K28Z014.datum968.translatedRoot Elkies28.K28Z014.datum969.translatedRoot Elkies28.K28Z014.datum970.translatedRoot
    Elkies28.K28Z014.datum968.exponent Elkies28.K28Z014.datum969.exponent Elkies28.K28Z014.datum970.exponent
    Elkies28.K28Z014.datum968.root Elkies28.K28Z014.datum969.root Elkies28.K28Z014.datum970.root
    62385 62386 62387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum968 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum968 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum968 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum969 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum969 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum969 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum970 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum970 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum970 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144035) =
      [(62385, 2), (62386, 2), (62387, 2)])

/-- Fully split scalar CSR row 144036, above 781633. -/
theorem row_144036 : ordinaryPi (FullData.A.row (144036 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781633) := ⟨Elkies28.K28Z014.datum977.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144036 : Fin 149155) 781633
    Elkies28.K28Z014.datum977.translatedRoot Elkies28.K28Z014.datum978.translatedRoot Elkies28.K28Z014.datum979.translatedRoot
    Elkies28.K28Z014.datum977.exponent Elkies28.K28Z014.datum978.exponent Elkies28.K28Z014.datum979.exponent
    Elkies28.K28Z014.datum977.root Elkies28.K28Z014.datum978.root Elkies28.K28Z014.datum979.root
    62394 62395 62396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum977 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum977 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum977 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum978 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum978 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum978 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum979 ∈ Elkies28.K28C311.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum979 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum979 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144036) =
      [(62394, 2), (62395, 2), (62396, 2)])

/-- Fully split scalar CSR row 144037, above 781741. -/
theorem row_144037 : ordinaryPi (FullData.A.row (144037 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781741) := ⟨Elkies28.K28Z014.datum983.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144037 : Fin 149155) 781741
    Elkies28.K28Z014.datum983.translatedRoot Elkies28.K28Z014.datum984.translatedRoot Elkies28.K28Z014.datum985.translatedRoot
    Elkies28.K28Z014.datum983.exponent Elkies28.K28Z014.datum984.exponent Elkies28.K28Z014.datum985.exponent
    Elkies28.K28Z014.datum983.root Elkies28.K28Z014.datum984.root Elkies28.K28Z014.datum985.root
    62400 62401 62402
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum983 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum983 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum983 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum984 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum984 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum984 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum985 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum985 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum985 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62402, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144037) =
      [(62400, 2), (62401, 2), (62402, 2)])

/-- Fully split scalar CSR row 144038, above 781897. -/
theorem row_144038 : ordinaryPi (FullData.A.row (144038 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781897) := ⟨Elkies28.K28Z014.datum990.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144038 : Fin 149155) 781897
    Elkies28.K28Z014.datum990.translatedRoot Elkies28.K28Z014.datum991.translatedRoot Elkies28.K28Z014.datum992.translatedRoot
    Elkies28.K28Z014.datum990.exponent Elkies28.K28Z014.datum991.exponent Elkies28.K28Z014.datum992.exponent
    Elkies28.K28Z014.datum990.root Elkies28.K28Z014.datum991.root Elkies28.K28Z014.datum992.root
    62407 62408 62409
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum990 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum990 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum990 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum991 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum991 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum991 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum992 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum992 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum992 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62409, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144038) =
      [(62407, 2), (62408, 2), (62409, 2)])

/-- Fully split scalar CSR row 144039, above 781967. -/
theorem row_144039 : ordinaryPi (FullData.A.row (144039 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781967) := ⟨Elkies28.K28Z014.datum994.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144039 : Fin 149155) 781967
    Elkies28.K28Z014.datum994.translatedRoot Elkies28.K28Z014.datum995.translatedRoot Elkies28.K28Z014.datum996.translatedRoot
    Elkies28.K28Z014.datum994.exponent Elkies28.K28Z014.datum995.exponent Elkies28.K28Z014.datum996.exponent
    Elkies28.K28Z014.datum994.root Elkies28.K28Z014.datum995.root Elkies28.K28Z014.datum996.root
    62411 62412 62413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum994 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum994 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum994 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum995 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum995 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum995 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum996 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum996 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum996 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144039) =
      [(62411, 2), (62412, 2), (62413, 2)])

/-- Fully split scalar CSR row 144040, above 781999. -/
theorem row_144040 : ordinaryPi (FullData.A.row (144040 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 781999) := ⟨Elkies28.K28Z014.datum999.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144040 : Fin 149155) 781999
    Elkies28.K28Z014.datum999.translatedRoot Elkies28.K28Z015.datum000.translatedRoot Elkies28.K28Z015.datum001.translatedRoot
    Elkies28.K28Z014.datum999.exponent Elkies28.K28Z015.datum000.exponent Elkies28.K28Z015.datum001.exponent
    Elkies28.K28Z014.datum999.root Elkies28.K28Z015.datum000.root Elkies28.K28Z015.datum001.root
    62416 62417 62418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum999 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum999 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum999 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum000 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum000 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum000 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum001 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum001 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum001 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144040) =
      [(62416, 2), (62417, 2), (62418, 2)])

/-- Fully split scalar CSR row 144041, above 782147. -/
theorem row_144041 : ordinaryPi (FullData.A.row (144041 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 782147) := ⟨Elkies28.K28Z015.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144041 : Fin 149155) 782147
    Elkies28.K28Z015.datum007.translatedRoot Elkies28.K28Z015.datum008.translatedRoot Elkies28.K28Z015.datum009.translatedRoot
    Elkies28.K28Z015.datum007.exponent Elkies28.K28Z015.datum008.exponent Elkies28.K28Z015.datum009.exponent
    Elkies28.K28Z015.datum007.root Elkies28.K28Z015.datum008.root Elkies28.K28Z015.datum009.root
    62424 62425 62426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum007 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum007 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum007 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum008 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum008 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum008 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum009 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum009 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum009 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144041) =
      [(62424, 2), (62425, 2), (62426, 2)])

/-- Fully split scalar CSR row 144042, above 782209. -/
theorem row_144042 : ordinaryPi (FullData.A.row (144042 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 782209) := ⟨Elkies28.K28Z015.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144042 : Fin 149155) 782209
    Elkies28.K28Z015.datum013.translatedRoot Elkies28.K28Z015.datum014.translatedRoot Elkies28.K28Z015.datum015.translatedRoot
    Elkies28.K28Z015.datum013.exponent Elkies28.K28Z015.datum014.exponent Elkies28.K28Z015.datum015.exponent
    Elkies28.K28Z015.datum013.root Elkies28.K28Z015.datum014.root Elkies28.K28Z015.datum015.root
    62430 62431 62432
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum013 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum013 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum013 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum014 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum014 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum014 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum015 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum015 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum015 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62432, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144042) =
      [(62430, 2), (62431, 2), (62432, 2)])

/-- Fully split scalar CSR row 144043, above 782231. -/
theorem row_144043 : ordinaryPi (FullData.A.row (144043 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 782231) := ⟨Elkies28.K28Z015.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144043 : Fin 149155) 782231
    Elkies28.K28Z015.datum017.translatedRoot Elkies28.K28Z015.datum018.translatedRoot Elkies28.K28Z015.datum019.translatedRoot
    Elkies28.K28Z015.datum017.exponent Elkies28.K28Z015.datum018.exponent Elkies28.K28Z015.datum019.exponent
    Elkies28.K28Z015.datum017.root Elkies28.K28Z015.datum018.root Elkies28.K28Z015.datum019.root
    62434 62435 62436
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum017 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum017 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum017 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum018 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum018 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum018 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum019 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum019 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum019 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62436, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144043) =
      [(62434, 2), (62435, 2), (62436, 2)])

/-- Fully split scalar CSR row 144044, above 782267. -/
theorem row_144044 : ordinaryPi (FullData.A.row (144044 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 782267) := ⟨Elkies28.K28Z015.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144044 : Fin 149155) 782267
    Elkies28.K28Z015.datum022.translatedRoot Elkies28.K28Z015.datum023.translatedRoot Elkies28.K28Z015.datum024.translatedRoot
    Elkies28.K28Z015.datum022.exponent Elkies28.K28Z015.datum023.exponent Elkies28.K28Z015.datum024.exponent
    Elkies28.K28Z015.datum022.root Elkies28.K28Z015.datum023.root Elkies28.K28Z015.datum024.root
    62439 62440 62441
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum022 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum022 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum022 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum023 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum023 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum023 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum024 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum024 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum024 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62441, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144044) =
      [(62439, 2), (62440, 2), (62441, 2)])

/-- Fully split scalar CSR row 144045, above 782371. -/
theorem row_144045 : ordinaryPi (FullData.A.row (144045 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 782371) := ⟨Elkies28.K28Z015.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144045 : Fin 149155) 782371
    Elkies28.K28Z015.datum028.translatedRoot Elkies28.K28Z015.datum029.translatedRoot Elkies28.K28Z015.datum030.translatedRoot
    Elkies28.K28Z015.datum028.exponent Elkies28.K28Z015.datum029.exponent Elkies28.K28Z015.datum030.exponent
    Elkies28.K28Z015.datum028.root Elkies28.K28Z015.datum029.root Elkies28.K28Z015.datum030.root
    62445 62446 62447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum028 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum028 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum028 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum029 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum029 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum029 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum030 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum030 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum030 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144045) =
      [(62445, 2), (62446, 2), (62447, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
