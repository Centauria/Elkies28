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
/-- Fully split scalar CSR row 142146, above 626597. -/
theorem row_142146 : ordinaryPi (FullData.A.row (142146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 626597) := ⟨Elkies28.K28Z003.datum534.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142146 : Fin 149155) 626597
    Elkies28.K28Z003.datum534.translatedRoot Elkies28.K28Z003.datum535.translatedRoot Elkies28.K28Z003.datum536.translatedRoot
    Elkies28.K28Z003.datum534.exponent Elkies28.K28Z003.datum535.exponent Elkies28.K28Z003.datum536.exponent
    Elkies28.K28Z003.datum534.root Elkies28.K28Z003.datum535.root Elkies28.K28Z003.datum536.root
    50951 50952 50953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum534 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum534 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum534 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum535 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum535 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum535 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum536 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum536 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum536 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142146) =
      [(50951, 2), (50952, 2), (50953, 2)])

/-- Fully split scalar CSR row 142147, above 626609. -/
theorem row_142147 : ordinaryPi (FullData.A.row (142147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 626609) := ⟨Elkies28.K28Z003.datum538.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142147 : Fin 149155) 626609
    Elkies28.K28Z003.datum538.translatedRoot Elkies28.K28Z003.datum539.translatedRoot Elkies28.K28Z003.datum540.translatedRoot
    Elkies28.K28Z003.datum538.exponent Elkies28.K28Z003.datum539.exponent Elkies28.K28Z003.datum540.exponent
    Elkies28.K28Z003.datum538.root Elkies28.K28Z003.datum539.root Elkies28.K28Z003.datum540.root
    50955 50956 50957
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum538 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum538 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum538 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum539 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum539 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum539 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum540 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum540 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum540 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum540 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum540 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50957, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142147) =
      [(50955, 2), (50956, 2), (50957, 2)])

/-- Fully split scalar CSR row 142148, above 626623. -/
theorem row_142148 : ordinaryPi (FullData.A.row (142148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 626623) := ⟨Elkies28.K28Z003.datum542.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142148 : Fin 149155) 626623
    Elkies28.K28Z003.datum542.translatedRoot Elkies28.K28Z003.datum543.translatedRoot Elkies28.K28Z003.datum544.translatedRoot
    Elkies28.K28Z003.datum542.exponent Elkies28.K28Z003.datum543.exponent Elkies28.K28Z003.datum544.exponent
    Elkies28.K28Z003.datum542.root Elkies28.K28Z003.datum543.root Elkies28.K28Z003.datum544.root
    50959 50960 50961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum542 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum542 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum542 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum543 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum543 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum543 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum544 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum544 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum544 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142148) =
      [(50959, 2), (50960, 2), (50961, 2)])

/-- Fully split scalar CSR row 142149, above 626663. -/
theorem row_142149 : ordinaryPi (FullData.A.row (142149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 626663) := ⟨Elkies28.K28Z003.datum547.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142149 : Fin 149155) 626663
    Elkies28.K28Z003.datum547.translatedRoot Elkies28.K28Z003.datum548.translatedRoot Elkies28.K28Z003.datum549.translatedRoot
    Elkies28.K28Z003.datum547.exponent Elkies28.K28Z003.datum548.exponent Elkies28.K28Z003.datum549.exponent
    Elkies28.K28Z003.datum547.root Elkies28.K28Z003.datum548.root Elkies28.K28Z003.datum549.root
    50964 50965 50966
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum547 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum547 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum547 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum548 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum548 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum548 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum549 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum549 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum549 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50966, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142149) =
      [(50964, 2), (50965, 2), (50966, 2)])

/-- Fully split scalar CSR row 142150, above 626701. -/
theorem row_142150 : ordinaryPi (FullData.A.row (142150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 626701) := ⟨Elkies28.K28Z003.datum552.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142150 : Fin 149155) 626701
    Elkies28.K28Z003.datum552.translatedRoot Elkies28.K28Z003.datum553.translatedRoot Elkies28.K28Z003.datum554.translatedRoot
    Elkies28.K28Z003.datum552.exponent Elkies28.K28Z003.datum553.exponent Elkies28.K28Z003.datum554.exponent
    Elkies28.K28Z003.datum552.root Elkies28.K28Z003.datum553.root Elkies28.K28Z003.datum554.root
    50969 50970 50971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum552 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum552 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum552 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum553 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum553 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum553 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum554 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum554 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum554 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142150) =
      [(50969, 2), (50970, 2), (50971, 2)])

/-- Fully split scalar CSR row 142151, above 626723. -/
theorem row_142151 : ordinaryPi (FullData.A.row (142151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 626723) := ⟨Elkies28.K28Z003.datum557.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142151 : Fin 149155) 626723
    Elkies28.K28Z003.datum557.translatedRoot Elkies28.K28Z003.datum558.translatedRoot Elkies28.K28Z003.datum559.translatedRoot
    Elkies28.K28Z003.datum557.exponent Elkies28.K28Z003.datum558.exponent Elkies28.K28Z003.datum559.exponent
    Elkies28.K28Z003.datum557.root Elkies28.K28Z003.datum558.root Elkies28.K28Z003.datum559.root
    50974 50975 50976
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum557 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum557 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum557 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum558 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum558 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum558 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum559 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum559 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum559 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50976, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142151) =
      [(50974, 2), (50975, 2), (50976, 2)])

/-- Fully split scalar CSR row 142152, above 626761. -/
theorem row_142152 : ordinaryPi (FullData.A.row (142152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 626761) := ⟨Elkies28.K28Z003.datum562.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142152 : Fin 149155) 626761
    Elkies28.K28Z003.datum562.translatedRoot Elkies28.K28Z003.datum563.translatedRoot Elkies28.K28Z003.datum564.translatedRoot
    Elkies28.K28Z003.datum562.exponent Elkies28.K28Z003.datum563.exponent Elkies28.K28Z003.datum564.exponent
    Elkies28.K28Z003.datum562.root Elkies28.K28Z003.datum563.root Elkies28.K28Z003.datum564.root
    50979 50980 50981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum562 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum562 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum562 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum563 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum563 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum563 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum564 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum564 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum564 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142152) =
      [(50979, 2), (50980, 2), (50981, 2)])

/-- Fully split scalar CSR row 142153, above 626837. -/
theorem row_142153 : ordinaryPi (FullData.A.row (142153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 626837) := ⟨Elkies28.K28Z003.datum567.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142153 : Fin 149155) 626837
    Elkies28.K28Z003.datum567.translatedRoot Elkies28.K28Z003.datum568.translatedRoot Elkies28.K28Z003.datum569.translatedRoot
    Elkies28.K28Z003.datum567.exponent Elkies28.K28Z003.datum568.exponent Elkies28.K28Z003.datum569.exponent
    Elkies28.K28Z003.datum567.root Elkies28.K28Z003.datum568.root Elkies28.K28Z003.datum569.root
    50984 50985 50986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum567 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum567 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum567 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum568 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum568 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum568 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum569 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum569 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum569 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142153) =
      [(50984, 2), (50985, 2), (50986, 2)])

/-- Fully split scalar CSR row 142154, above 627017. -/
theorem row_142154 : ordinaryPi (FullData.A.row (142154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 627017) := ⟨Elkies28.K28Z003.datum573.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142154 : Fin 149155) 627017
    Elkies28.K28Z003.datum573.translatedRoot Elkies28.K28Z003.datum574.translatedRoot Elkies28.K28Z003.datum575.translatedRoot
    Elkies28.K28Z003.datum573.exponent Elkies28.K28Z003.datum574.exponent Elkies28.K28Z003.datum575.exponent
    Elkies28.K28Z003.datum573.root Elkies28.K28Z003.datum574.root Elkies28.K28Z003.datum575.root
    50990 50991 50992
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum573 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum573 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum573 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum574 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum574 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum574 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum574 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum574 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum575 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum575 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum575 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50992, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142154) =
      [(50990, 2), (50991, 2), (50992, 2)])

/-- Fully split scalar CSR row 142155, above 627091. -/
theorem row_142155 : ordinaryPi (FullData.A.row (142155 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 627091) := ⟨Elkies28.K28Z003.datum581.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142155 : Fin 149155) 627091
    Elkies28.K28Z003.datum581.translatedRoot Elkies28.K28Z003.datum582.translatedRoot Elkies28.K28Z003.datum583.translatedRoot
    Elkies28.K28Z003.datum581.exponent Elkies28.K28Z003.datum582.exponent Elkies28.K28Z003.datum583.exponent
    Elkies28.K28Z003.datum581.root Elkies28.K28Z003.datum582.root Elkies28.K28Z003.datum583.root
    50998 50999 51000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum581 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum581 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum581 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum582 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum582 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum582 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum583 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum583 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum583 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142155) =
      [(50998, 2), (50999, 2), (51000, 2)])

/-- Fully split scalar CSR row 142156, above 627271. -/
theorem row_142156 : ordinaryPi (FullData.A.row (142156 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 627271) := ⟨Elkies28.K28Z003.datum594.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142156 : Fin 149155) 627271
    Elkies28.K28Z003.datum594.translatedRoot Elkies28.K28Z003.datum595.translatedRoot Elkies28.K28Z003.datum596.translatedRoot
    Elkies28.K28Z003.datum594.exponent Elkies28.K28Z003.datum595.exponent Elkies28.K28Z003.datum596.exponent
    Elkies28.K28Z003.datum594.root Elkies28.K28Z003.datum595.root Elkies28.K28Z003.datum596.root
    51011 51012 51013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum594 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum594 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum594 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum595 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum595 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum595 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum596 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum596 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum596 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142156) =
      [(51011, 2), (51012, 2), (51013, 2)])

/-- Fully split scalar CSR row 142157, above 627379. -/
theorem row_142157 : ordinaryPi (FullData.A.row (142157 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 627379) := ⟨Elkies28.K28Z003.datum599.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142157 : Fin 149155) 627379
    Elkies28.K28Z003.datum599.translatedRoot Elkies28.K28Z003.datum600.translatedRoot Elkies28.K28Z003.datum601.translatedRoot
    Elkies28.K28Z003.datum599.exponent Elkies28.K28Z003.datum600.exponent Elkies28.K28Z003.datum601.exponent
    Elkies28.K28Z003.datum599.root Elkies28.K28Z003.datum600.root Elkies28.K28Z003.datum601.root
    51016 51017 51018
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum599 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum599 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum599 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum600 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum600 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum600 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum601 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum601 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum601 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51018, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142157) =
      [(51016, 2), (51017, 2), (51018, 2)])

/-- Fully split scalar CSR row 142158, above 627383. -/
theorem row_142158 : ordinaryPi (FullData.A.row (142158 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 627383) := ⟨Elkies28.K28Z003.datum602.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142158 : Fin 149155) 627383
    Elkies28.K28Z003.datum602.translatedRoot Elkies28.K28Z003.datum603.translatedRoot Elkies28.K28Z003.datum604.translatedRoot
    Elkies28.K28Z003.datum602.exponent Elkies28.K28Z003.datum603.exponent Elkies28.K28Z003.datum604.exponent
    Elkies28.K28Z003.datum602.root Elkies28.K28Z003.datum603.root Elkies28.K28Z003.datum604.root
    51019 51020 51021
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum602 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum602 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum602 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum603 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum603 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum603 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum604 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum604 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum604 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51021, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142158) =
      [(51019, 2), (51020, 2), (51021, 2)])

/-- Fully split scalar CSR row 142159, above 627491. -/
theorem row_142159 : ordinaryPi (FullData.A.row (142159 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 627491) := ⟨Elkies28.K28Z003.datum609.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142159 : Fin 149155) 627491
    Elkies28.K28Z003.datum609.translatedRoot Elkies28.K28Z003.datum610.translatedRoot Elkies28.K28Z003.datum611.translatedRoot
    Elkies28.K28Z003.datum609.exponent Elkies28.K28Z003.datum610.exponent Elkies28.K28Z003.datum611.exponent
    Elkies28.K28Z003.datum609.root Elkies28.K28Z003.datum610.root Elkies28.K28Z003.datum611.root
    51026 51027 51028
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum609 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum609 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum609 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum610 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum610 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum610 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum611 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum611 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum611 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51028, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142159) =
      [(51026, 2), (51027, 2), (51028, 2)])

/-- Fully split scalar CSR row 142160, above 627659. -/
theorem row_142160 : ordinaryPi (FullData.A.row (142160 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 627659) := ⟨Elkies28.K28Z003.datum615.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142160 : Fin 149155) 627659
    Elkies28.K28Z003.datum615.translatedRoot Elkies28.K28Z003.datum616.translatedRoot Elkies28.K28Z003.datum617.translatedRoot
    Elkies28.K28Z003.datum615.exponent Elkies28.K28Z003.datum616.exponent Elkies28.K28Z003.datum617.exponent
    Elkies28.K28Z003.datum615.root Elkies28.K28Z003.datum616.root Elkies28.K28Z003.datum617.root
    51032 51033 51034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum615 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum615 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum615 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum616 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum616 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum616 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum617 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum617 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum617 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142160) =
      [(51032, 2), (51033, 2), (51034, 2)])

/-- Fully split scalar CSR row 142161, above 627787. -/
theorem row_142161 : ordinaryPi (FullData.A.row (142161 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 627787) := ⟨Elkies28.K28Z003.datum624.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142161 : Fin 149155) 627787
    Elkies28.K28Z003.datum624.translatedRoot Elkies28.K28Z003.datum625.translatedRoot Elkies28.K28Z003.datum626.translatedRoot
    Elkies28.K28Z003.datum624.exponent Elkies28.K28Z003.datum625.exponent Elkies28.K28Z003.datum626.exponent
    Elkies28.K28Z003.datum624.root Elkies28.K28Z003.datum625.root Elkies28.K28Z003.datum626.root
    51041 51042 51043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum624 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum624 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum624 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum625 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum625 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum625 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum626 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum626 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum626 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142161) =
      [(51041, 2), (51042, 2), (51043, 2)])

/-- Fully split scalar CSR row 142162, above 627901. -/
theorem row_142162 : ordinaryPi (FullData.A.row (142162 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 627901) := ⟨Elkies28.K28Z003.datum630.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142162 : Fin 149155) 627901
    Elkies28.K28Z003.datum630.translatedRoot Elkies28.K28Z003.datum631.translatedRoot Elkies28.K28Z003.datum632.translatedRoot
    Elkies28.K28Z003.datum630.exponent Elkies28.K28Z003.datum631.exponent Elkies28.K28Z003.datum632.exponent
    Elkies28.K28Z003.datum630.root Elkies28.K28Z003.datum631.root Elkies28.K28Z003.datum632.root
    51047 51048 51049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum630 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum630 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum630 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum631 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum631 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum631 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum632 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum632 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum632 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142162) =
      [(51047, 2), (51048, 2), (51049, 2)])

/-- Fully split scalar CSR row 142163, above 627911. -/
theorem row_142163 : ordinaryPi (FullData.A.row (142163 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 627911) := ⟨Elkies28.K28Z003.datum633.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142163 : Fin 149155) 627911
    Elkies28.K28Z003.datum633.translatedRoot Elkies28.K28Z003.datum634.translatedRoot Elkies28.K28Z003.datum635.translatedRoot
    Elkies28.K28Z003.datum633.exponent Elkies28.K28Z003.datum634.exponent Elkies28.K28Z003.datum635.exponent
    Elkies28.K28Z003.datum633.root Elkies28.K28Z003.datum634.root Elkies28.K28Z003.datum635.root
    51050 51051 51052
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum633 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum633 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum633 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum634 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum634 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum634 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum635 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum635 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum635 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51052, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142163) =
      [(51050, 2), (51051, 2), (51052, 2)])

/-- Fully split scalar CSR row 142164, above 628021. -/
theorem row_142164 : ordinaryPi (FullData.A.row (142164 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 628021) := ⟨Elkies28.K28Z003.datum639.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142164 : Fin 149155) 628021
    Elkies28.K28Z003.datum639.translatedRoot Elkies28.K28Z003.datum640.translatedRoot Elkies28.K28Z003.datum641.translatedRoot
    Elkies28.K28Z003.datum639.exponent Elkies28.K28Z003.datum640.exponent Elkies28.K28Z003.datum641.exponent
    Elkies28.K28Z003.datum639.root Elkies28.K28Z003.datum640.root Elkies28.K28Z003.datum641.root
    51056 51057 51058
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum639 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum639 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum639 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum640 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum640 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum640 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum641 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum641 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum641 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51058, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142164) =
      [(51056, 2), (51057, 2), (51058, 2)])

/-- Fully split scalar CSR row 142165, above 628049. -/
theorem row_142165 : ordinaryPi (FullData.A.row (142165 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 628049) := ⟨Elkies28.K28Z003.datum643.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142165 : Fin 149155) 628049
    Elkies28.K28Z003.datum643.translatedRoot Elkies28.K28Z003.datum644.translatedRoot Elkies28.K28Z003.datum645.translatedRoot
    Elkies28.K28Z003.datum643.exponent Elkies28.K28Z003.datum644.exponent Elkies28.K28Z003.datum645.exponent
    Elkies28.K28Z003.datum643.root Elkies28.K28Z003.datum644.root Elkies28.K28Z003.datum645.root
    51060 51061 51062
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum643 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum643 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum643 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum644 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum644 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum644 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum645 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum645 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum645 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51062, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142165) =
      [(51060, 2), (51061, 2), (51062, 2)])

/-- Fully split scalar CSR row 142166, above 628057. -/
theorem row_142166 : ordinaryPi (FullData.A.row (142166 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 628057) := ⟨Elkies28.K28Z003.datum647.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142166 : Fin 149155) 628057
    Elkies28.K28Z003.datum647.translatedRoot Elkies28.K28Z003.datum648.translatedRoot Elkies28.K28Z003.datum649.translatedRoot
    Elkies28.K28Z003.datum647.exponent Elkies28.K28Z003.datum648.exponent Elkies28.K28Z003.datum649.exponent
    Elkies28.K28Z003.datum647.root Elkies28.K28Z003.datum648.root Elkies28.K28Z003.datum649.root
    51064 51065 51066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum647 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum647 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum647 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum648 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum648 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum648 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum649 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum649 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum649 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142166) =
      [(51064, 2), (51065, 2), (51066, 2)])

/-- Fully split scalar CSR row 142167, above 628139. -/
theorem row_142167 : ordinaryPi (FullData.A.row (142167 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 628139) := ⟨Elkies28.K28Z003.datum653.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142167 : Fin 149155) 628139
    Elkies28.K28Z003.datum653.translatedRoot Elkies28.K28Z003.datum654.translatedRoot Elkies28.K28Z003.datum655.translatedRoot
    Elkies28.K28Z003.datum653.exponent Elkies28.K28Z003.datum654.exponent Elkies28.K28Z003.datum655.exponent
    Elkies28.K28Z003.datum653.root Elkies28.K28Z003.datum654.root Elkies28.K28Z003.datum655.root
    51070 51071 51072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum653 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum653 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum653 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum654 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum654 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum654 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum655 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum655 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum655 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142167) =
      [(51070, 2), (51071, 2), (51072, 2)])

/-- Fully split scalar CSR row 142168, above 628217. -/
theorem row_142168 : ordinaryPi (FullData.A.row (142168 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 628217) := ⟨Elkies28.K28Z003.datum658.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142168 : Fin 149155) 628217
    Elkies28.K28Z003.datum658.translatedRoot Elkies28.K28Z003.datum659.translatedRoot Elkies28.K28Z003.datum660.translatedRoot
    Elkies28.K28Z003.datum658.exponent Elkies28.K28Z003.datum659.exponent Elkies28.K28Z003.datum660.exponent
    Elkies28.K28Z003.datum658.root Elkies28.K28Z003.datum659.root Elkies28.K28Z003.datum660.root
    51075 51076 51077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum658 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum658 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum658 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum659 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum659 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum659 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum660 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum660 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum660 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142168) =
      [(51075, 2), (51076, 2), (51077, 2)])

/-- Fully split scalar CSR row 142169, above 628301. -/
theorem row_142169 : ordinaryPi (FullData.A.row (142169 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 628301) := ⟨Elkies28.K28Z003.datum664.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142169 : Fin 149155) 628301
    Elkies28.K28Z003.datum664.translatedRoot Elkies28.K28Z003.datum665.translatedRoot Elkies28.K28Z003.datum666.translatedRoot
    Elkies28.K28Z003.datum664.exponent Elkies28.K28Z003.datum665.exponent Elkies28.K28Z003.datum666.exponent
    Elkies28.K28Z003.datum664.root Elkies28.K28Z003.datum665.root Elkies28.K28Z003.datum666.root
    51081 51082 51083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum664 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum664 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum664 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum665 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum665 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum665 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum666 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum666 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum666 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142169) =
      [(51081, 2), (51082, 2), (51083, 2)])

/-- Fully split scalar CSR row 142170, above 628319. -/
theorem row_142170 : ordinaryPi (FullData.A.row (142170 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 628319) := ⟨Elkies28.K28Z003.datum667.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142170 : Fin 149155) 628319
    Elkies28.K28Z003.datum667.translatedRoot Elkies28.K28Z003.datum668.translatedRoot Elkies28.K28Z003.datum669.translatedRoot
    Elkies28.K28Z003.datum667.exponent Elkies28.K28Z003.datum668.exponent Elkies28.K28Z003.datum669.exponent
    Elkies28.K28Z003.datum667.root Elkies28.K28Z003.datum668.root Elkies28.K28Z003.datum669.root
    51084 51085 51086
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum667 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum667 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum667 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum668 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum668 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum668 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum669 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum669 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum669 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51086, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142170) =
      [(51084, 2), (51085, 2), (51086, 2)])

/-- Fully split scalar CSR row 142171, above 628357. -/
theorem row_142171 : ordinaryPi (FullData.A.row (142171 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 628357) := ⟨Elkies28.K28Z003.datum670.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142171 : Fin 149155) 628357
    Elkies28.K28Z003.datum670.translatedRoot Elkies28.K28Z003.datum671.translatedRoot Elkies28.K28Z003.datum672.translatedRoot
    Elkies28.K28Z003.datum670.exponent Elkies28.K28Z003.datum671.exponent Elkies28.K28Z003.datum672.exponent
    Elkies28.K28Z003.datum670.root Elkies28.K28Z003.datum671.root Elkies28.K28Z003.datum672.root
    51087 51088 51089
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum670 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum670 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum670 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum671 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum671 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum671 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum672 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum672 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum672 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51089, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142171) =
      [(51087, 2), (51088, 2), (51089, 2)])

/-- Fully split scalar CSR row 142172, above 628363. -/
theorem row_142172 : ordinaryPi (FullData.A.row (142172 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 628363) := ⟨Elkies28.K28Z003.datum673.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142172 : Fin 149155) 628363
    Elkies28.K28Z003.datum673.translatedRoot Elkies28.K28Z003.datum674.translatedRoot Elkies28.K28Z003.datum675.translatedRoot
    Elkies28.K28Z003.datum673.exponent Elkies28.K28Z003.datum674.exponent Elkies28.K28Z003.datum675.exponent
    Elkies28.K28Z003.datum673.root Elkies28.K28Z003.datum674.root Elkies28.K28Z003.datum675.root
    51090 51091 51092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum673 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum673 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum673 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum674 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum674 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum674 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum675 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum675 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum675 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142172) =
      [(51090, 2), (51091, 2), (51092, 2)])

/-- Fully split scalar CSR row 142173, above 628373. -/
theorem row_142173 : ordinaryPi (FullData.A.row (142173 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 628373) := ⟨Elkies28.K28Z003.datum676.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142173 : Fin 149155) 628373
    Elkies28.K28Z003.datum676.translatedRoot Elkies28.K28Z003.datum677.translatedRoot Elkies28.K28Z003.datum678.translatedRoot
    Elkies28.K28Z003.datum676.exponent Elkies28.K28Z003.datum677.exponent Elkies28.K28Z003.datum678.exponent
    Elkies28.K28Z003.datum676.root Elkies28.K28Z003.datum677.root Elkies28.K28Z003.datum678.root
    51093 51094 51095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum676 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum676 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum676 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum677 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum677 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum677 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum678 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum678 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum678 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142173) =
      [(51093, 2), (51094, 2), (51095, 2)])

/-- Fully split scalar CSR row 142174, above 628391. -/
theorem row_142174 : ordinaryPi (FullData.A.row (142174 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 628391) := ⟨Elkies28.K28Z003.datum680.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142174 : Fin 149155) 628391
    Elkies28.K28Z003.datum680.translatedRoot Elkies28.K28Z003.datum681.translatedRoot Elkies28.K28Z003.datum682.translatedRoot
    Elkies28.K28Z003.datum680.exponent Elkies28.K28Z003.datum681.exponent Elkies28.K28Z003.datum682.exponent
    Elkies28.K28Z003.datum680.root Elkies28.K28Z003.datum681.root Elkies28.K28Z003.datum682.root
    51097 51098 51099
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum680 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum680 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum680 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum681 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum681 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum681 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum682 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum682 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum682 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51099, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142174) =
      [(51097, 2), (51098, 2), (51099, 2)])

/-- Fully split scalar CSR row 142175, above 628651. -/
theorem row_142175 : ordinaryPi (FullData.A.row (142175 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 628651) := ⟨Elkies28.K28Z003.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142175 : Fin 149155) 628651
    Elkies28.K28Z003.datum692.translatedRoot Elkies28.K28Z003.datum693.translatedRoot Elkies28.K28Z003.datum694.translatedRoot
    Elkies28.K28Z003.datum692.exponent Elkies28.K28Z003.datum693.exponent Elkies28.K28Z003.datum694.exponent
    Elkies28.K28Z003.datum692.root Elkies28.K28Z003.datum693.root Elkies28.K28Z003.datum694.root
    51109 51110 51111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum692 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum692 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum692 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum693 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum693 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum693 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum694 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum694 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum694 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142175) =
      [(51109, 2), (51110, 2), (51111, 2)])

/-- Fully split scalar CSR row 142176, above 628673. -/
theorem row_142176 : ordinaryPi (FullData.A.row (142176 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 628673) := ⟨Elkies28.K28Z003.datum695.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142176 : Fin 149155) 628673
    Elkies28.K28Z003.datum695.translatedRoot Elkies28.K28Z003.datum696.translatedRoot Elkies28.K28Z003.datum697.translatedRoot
    Elkies28.K28Z003.datum695.exponent Elkies28.K28Z003.datum696.exponent Elkies28.K28Z003.datum697.exponent
    Elkies28.K28Z003.datum695.root Elkies28.K28Z003.datum696.root Elkies28.K28Z003.datum697.root
    51112 51113 51114
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum695 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum695 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum695 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum696 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum696 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum696 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum697 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum697 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum697 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51114, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142176) =
      [(51112, 2), (51113, 2), (51114, 2)])

/-- Fully split scalar CSR row 142177, above 628679. -/
theorem row_142177 : ordinaryPi (FullData.A.row (142177 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 628679) := ⟨Elkies28.K28Z003.datum698.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142177 : Fin 149155) 628679
    Elkies28.K28Z003.datum698.translatedRoot Elkies28.K28Z003.datum699.translatedRoot Elkies28.K28Z003.datum700.translatedRoot
    Elkies28.K28Z003.datum698.exponent Elkies28.K28Z003.datum699.exponent Elkies28.K28Z003.datum700.exponent
    Elkies28.K28Z003.datum698.root Elkies28.K28Z003.datum699.root Elkies28.K28Z003.datum700.root
    51115 51116 51117
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum698 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum698 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum698 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum699 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum699 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum699 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum700 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum700 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum700 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51117, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142177) =
      [(51115, 2), (51116, 2), (51117, 2)])

/-- Fully split scalar CSR row 142178, above 628861. -/
theorem row_142178 : ordinaryPi (FullData.A.row (142178 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 628861) := ⟨Elkies28.K28Z003.datum711.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142178 : Fin 149155) 628861
    Elkies28.K28Z003.datum711.translatedRoot Elkies28.K28Z003.datum712.translatedRoot Elkies28.K28Z003.datum713.translatedRoot
    Elkies28.K28Z003.datum711.exponent Elkies28.K28Z003.datum712.exponent Elkies28.K28Z003.datum713.exponent
    Elkies28.K28Z003.datum711.root Elkies28.K28Z003.datum712.root Elkies28.K28Z003.datum713.root
    51128 51129 51130
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum711 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum711 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum711 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum712 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum712 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum712 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum713 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum713 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum713 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51130, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142178) =
      [(51128, 2), (51129, 2), (51130, 2)])

/-- Fully split scalar CSR row 142179, above 629113. -/
theorem row_142179 : ordinaryPi (FullData.A.row (142179 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 629113) := ⟨Elkies28.K28Z003.datum728.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142179 : Fin 149155) 629113
    Elkies28.K28Z003.datum728.translatedRoot Elkies28.K28Z003.datum729.translatedRoot Elkies28.K28Z003.datum730.translatedRoot
    Elkies28.K28Z003.datum728.exponent Elkies28.K28Z003.datum729.exponent Elkies28.K28Z003.datum730.exponent
    Elkies28.K28Z003.datum728.root Elkies28.K28Z003.datum729.root Elkies28.K28Z003.datum730.root
    51145 51146 51147
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum728 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum728 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum728 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum729 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum729 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum729 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum730 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum730 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum730 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51147, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142179) =
      [(51145, 2), (51146, 2), (51147, 2)])

/-- Fully split scalar CSR row 142180, above 629137. -/
theorem row_142180 : ordinaryPi (FullData.A.row (142180 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 629137) := ⟨Elkies28.K28Z003.datum731.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142180 : Fin 149155) 629137
    Elkies28.K28Z003.datum731.translatedRoot Elkies28.K28Z003.datum732.translatedRoot Elkies28.K28Z003.datum733.translatedRoot
    Elkies28.K28Z003.datum731.exponent Elkies28.K28Z003.datum732.exponent Elkies28.K28Z003.datum733.exponent
    Elkies28.K28Z003.datum731.root Elkies28.K28Z003.datum732.root Elkies28.K28Z003.datum733.root
    51148 51149 51150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum731 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum731 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum731 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum732 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum732 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum732 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum733 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum733 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum733 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142180) =
      [(51148, 2), (51149, 2), (51150, 2)])

/-- Fully split scalar CSR row 142181, above 629371. -/
theorem row_142181 : ordinaryPi (FullData.A.row (142181 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 629371) := ⟨Elkies28.K28Z003.datum737.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142181 : Fin 149155) 629371
    Elkies28.K28Z003.datum737.translatedRoot Elkies28.K28Z003.datum738.translatedRoot Elkies28.K28Z003.datum739.translatedRoot
    Elkies28.K28Z003.datum737.exponent Elkies28.K28Z003.datum738.exponent Elkies28.K28Z003.datum739.exponent
    Elkies28.K28Z003.datum737.root Elkies28.K28Z003.datum738.root Elkies28.K28Z003.datum739.root
    51154 51155 51156
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum737 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum737 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum737 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum738 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum738 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum738 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum739 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum739 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum739 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum739 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum739 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51156, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142181) =
      [(51154, 2), (51155, 2), (51156, 2)])

/-- Fully split scalar CSR row 142182, above 629383. -/
theorem row_142182 : ordinaryPi (FullData.A.row (142182 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 629383) := ⟨Elkies28.K28Z003.datum741.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142182 : Fin 149155) 629383
    Elkies28.K28Z003.datum741.translatedRoot Elkies28.K28Z003.datum742.translatedRoot Elkies28.K28Z003.datum743.translatedRoot
    Elkies28.K28Z003.datum741.exponent Elkies28.K28Z003.datum742.exponent Elkies28.K28Z003.datum743.exponent
    Elkies28.K28Z003.datum741.root Elkies28.K28Z003.datum742.root Elkies28.K28Z003.datum743.root
    51158 51159 51160
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum741 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum741 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum741 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum742 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum742 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum742 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum743 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum743 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum743 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51160, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142182) =
      [(51158, 2), (51159, 2), (51160, 2)])

/-- Fully split scalar CSR row 142183, above 629537. -/
theorem row_142183 : ordinaryPi (FullData.A.row (142183 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 629537) := ⟨Elkies28.K28Z003.datum750.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142183 : Fin 149155) 629537
    Elkies28.K28Z003.datum750.translatedRoot Elkies28.K28Z003.datum751.translatedRoot Elkies28.K28Z003.datum752.translatedRoot
    Elkies28.K28Z003.datum750.exponent Elkies28.K28Z003.datum751.exponent Elkies28.K28Z003.datum752.exponent
    Elkies28.K28Z003.datum750.root Elkies28.K28Z003.datum751.root Elkies28.K28Z003.datum752.root
    51167 51168 51169
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum750 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum750 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum750 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum751 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum751 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum751 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum752 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum752 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum752 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51169, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142183) =
      [(51167, 2), (51168, 2), (51169, 2)])

/-- Fully split scalar CSR row 142184, above 629567. -/
theorem row_142184 : ordinaryPi (FullData.A.row (142184 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 629567) := ⟨Elkies28.K28Z003.datum753.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142184 : Fin 149155) 629567
    Elkies28.K28Z003.datum753.translatedRoot Elkies28.K28Z003.datum754.translatedRoot Elkies28.K28Z003.datum755.translatedRoot
    Elkies28.K28Z003.datum753.exponent Elkies28.K28Z003.datum754.exponent Elkies28.K28Z003.datum755.exponent
    Elkies28.K28Z003.datum753.root Elkies28.K28Z003.datum754.root Elkies28.K28Z003.datum755.root
    51170 51171 51172
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum753 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum753 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum753 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum754 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum754 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum754 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum755 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum755 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum755 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51172, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142184) =
      [(51170, 2), (51171, 2), (51172, 2)])

/-- Fully split scalar CSR row 142185, above 629653. -/
theorem row_142185 : ordinaryPi (FullData.A.row (142185 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 629653) := ⟨Elkies28.K28Z003.datum761.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142185 : Fin 149155) 629653
    Elkies28.K28Z003.datum761.translatedRoot Elkies28.K28Z003.datum762.translatedRoot Elkies28.K28Z003.datum763.translatedRoot
    Elkies28.K28Z003.datum761.exponent Elkies28.K28Z003.datum762.exponent Elkies28.K28Z003.datum763.exponent
    Elkies28.K28Z003.datum761.root Elkies28.K28Z003.datum762.root Elkies28.K28Z003.datum763.root
    51178 51179 51180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum761 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum761 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum761 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum762 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum762 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum762 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum763 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum763 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum763 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142185) =
      [(51178, 2), (51179, 2), (51180, 2)])

/-- Fully split scalar CSR row 142186, above 629743. -/
theorem row_142186 : ordinaryPi (FullData.A.row (142186 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 629743) := ⟨Elkies28.K28Z003.datum768.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142186 : Fin 149155) 629743
    Elkies28.K28Z003.datum768.translatedRoot Elkies28.K28Z003.datum769.translatedRoot Elkies28.K28Z003.datum770.translatedRoot
    Elkies28.K28Z003.datum768.exponent Elkies28.K28Z003.datum769.exponent Elkies28.K28Z003.datum770.exponent
    Elkies28.K28Z003.datum768.root Elkies28.K28Z003.datum769.root Elkies28.K28Z003.datum770.root
    51185 51186 51187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum768 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum768 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum768 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum769 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum769 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum769 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum770 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum770 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum770 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142186) =
      [(51185, 2), (51186, 2), (51187, 2)])

/-- Fully split scalar CSR row 142187, above 629747. -/
theorem row_142187 : ordinaryPi (FullData.A.row (142187 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 629747) := ⟨Elkies28.K28Z003.datum771.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142187 : Fin 149155) 629747
    Elkies28.K28Z003.datum771.translatedRoot Elkies28.K28Z003.datum772.translatedRoot Elkies28.K28Z003.datum773.translatedRoot
    Elkies28.K28Z003.datum771.exponent Elkies28.K28Z003.datum772.exponent Elkies28.K28Z003.datum773.exponent
    Elkies28.K28Z003.datum771.root Elkies28.K28Z003.datum772.root Elkies28.K28Z003.datum773.root
    51188 51189 51190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum771 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum771 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum771 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum772 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum772 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum772 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum773 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum773 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum773 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142187) =
      [(51188, 2), (51189, 2), (51190, 2)])

/-- Fully split scalar CSR row 142188, above 629767. -/
theorem row_142188 : ordinaryPi (FullData.A.row (142188 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 629767) := ⟨Elkies28.K28Z003.datum774.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142188 : Fin 149155) 629767
    Elkies28.K28Z003.datum774.translatedRoot Elkies28.K28Z003.datum775.translatedRoot Elkies28.K28Z003.datum776.translatedRoot
    Elkies28.K28Z003.datum774.exponent Elkies28.K28Z003.datum775.exponent Elkies28.K28Z003.datum776.exponent
    Elkies28.K28Z003.datum774.root Elkies28.K28Z003.datum775.root Elkies28.K28Z003.datum776.root
    51191 51192 51193
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum774 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum774 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum774 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum775 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum775 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum775 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum776 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum776 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum776 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51193, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142188) =
      [(51191, 2), (51192, 2), (51193, 2)])

/-- Fully split scalar CSR row 142189, above 629773. -/
theorem row_142189 : ordinaryPi (FullData.A.row (142189 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 629773) := ⟨Elkies28.K28Z003.datum777.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142189 : Fin 149155) 629773
    Elkies28.K28Z003.datum777.translatedRoot Elkies28.K28Z003.datum778.translatedRoot Elkies28.K28Z003.datum779.translatedRoot
    Elkies28.K28Z003.datum777.exponent Elkies28.K28Z003.datum778.exponent Elkies28.K28Z003.datum779.exponent
    Elkies28.K28Z003.datum777.root Elkies28.K28Z003.datum778.root Elkies28.K28Z003.datum779.root
    51194 51195 51196
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum777 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum777 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum777 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum778 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum778 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum778 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum779 ∈ Elkies28.K28C255.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum779 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum779 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51196, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142189) =
      [(51194, 2), (51195, 2), (51196, 2)])

/-- Fully split scalar CSR row 142190, above 629873. -/
theorem row_142190 : ordinaryPi (FullData.A.row (142190 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 629873) := ⟨Elkies28.K28Z003.datum783.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142190 : Fin 149155) 629873
    Elkies28.K28Z003.datum783.translatedRoot Elkies28.K28Z003.datum784.translatedRoot Elkies28.K28Z003.datum785.translatedRoot
    Elkies28.K28Z003.datum783.exponent Elkies28.K28Z003.datum784.exponent Elkies28.K28Z003.datum785.exponent
    Elkies28.K28Z003.datum783.root Elkies28.K28Z003.datum784.root Elkies28.K28Z003.datum785.root
    51200 51201 51202
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum783 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum783 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum783 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum784 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum784 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum784 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum785 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum785 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum785 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51202, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142190) =
      [(51200, 2), (51201, 2), (51202, 2)])

/-- Fully split scalar CSR row 142191, above 629897. -/
theorem row_142191 : ordinaryPi (FullData.A.row (142191 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 629897) := ⟨Elkies28.K28Z003.datum786.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142191 : Fin 149155) 629897
    Elkies28.K28Z003.datum786.translatedRoot Elkies28.K28Z003.datum787.translatedRoot Elkies28.K28Z003.datum788.translatedRoot
    Elkies28.K28Z003.datum786.exponent Elkies28.K28Z003.datum787.exponent Elkies28.K28Z003.datum788.exponent
    Elkies28.K28Z003.datum786.root Elkies28.K28Z003.datum787.root Elkies28.K28Z003.datum788.root
    51203 51204 51205
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum786 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum786 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum786 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum787 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum787 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum787 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum788 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum788 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum788 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51205, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142191) =
      [(51203, 2), (51204, 2), (51205, 2)])

/-- Fully split scalar CSR row 142192, above 629963. -/
theorem row_142192 : ordinaryPi (FullData.A.row (142192 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 629963) := ⟨Elkies28.K28Z003.datum791.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142192 : Fin 149155) 629963
    Elkies28.K28Z003.datum791.translatedRoot Elkies28.K28Z003.datum792.translatedRoot Elkies28.K28Z003.datum793.translatedRoot
    Elkies28.K28Z003.datum791.exponent Elkies28.K28Z003.datum792.exponent Elkies28.K28Z003.datum793.exponent
    Elkies28.K28Z003.datum791.root Elkies28.K28Z003.datum792.root Elkies28.K28Z003.datum793.root
    51208 51209 51210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum791 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum791 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum791 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum792 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum792 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum792 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum793 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum793 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum793 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142192) =
      [(51208, 2), (51209, 2), (51210, 2)])

/-- Fully split scalar CSR row 142193, above 629977. -/
theorem row_142193 : ordinaryPi (FullData.A.row (142193 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 629977) := ⟨Elkies28.K28Z003.datum794.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142193 : Fin 149155) 629977
    Elkies28.K28Z003.datum794.translatedRoot Elkies28.K28Z003.datum795.translatedRoot Elkies28.K28Z003.datum796.translatedRoot
    Elkies28.K28Z003.datum794.exponent Elkies28.K28Z003.datum795.exponent Elkies28.K28Z003.datum796.exponent
    Elkies28.K28Z003.datum794.root Elkies28.K28Z003.datum795.root Elkies28.K28Z003.datum796.root
    51211 51212 51213
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum794 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum794 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum794 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum795 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum795 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum795 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum796 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum796 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum796 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51213, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142193) =
      [(51211, 2), (51212, 2), (51213, 2)])

/-- Fully split scalar CSR row 142194, above 630101. -/
theorem row_142194 : ordinaryPi (FullData.A.row (142194 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 630101) := ⟨Elkies28.K28Z003.datum804.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142194 : Fin 149155) 630101
    Elkies28.K28Z003.datum804.translatedRoot Elkies28.K28Z003.datum805.translatedRoot Elkies28.K28Z003.datum806.translatedRoot
    Elkies28.K28Z003.datum804.exponent Elkies28.K28Z003.datum805.exponent Elkies28.K28Z003.datum806.exponent
    Elkies28.K28Z003.datum804.root Elkies28.K28Z003.datum805.root Elkies28.K28Z003.datum806.root
    51221 51222 51223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum804 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum804 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum804 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum805 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum805 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum805 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum806 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum806 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum806 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142194) =
      [(51221, 2), (51222, 2), (51223, 2)])

/-- Fully split scalar CSR row 142195, above 630467. -/
theorem row_142195 : ordinaryPi (FullData.A.row (142195 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 630467) := ⟨Elkies28.K28Z003.datum821.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142195 : Fin 149155) 630467
    Elkies28.K28Z003.datum821.translatedRoot Elkies28.K28Z003.datum822.translatedRoot Elkies28.K28Z003.datum823.translatedRoot
    Elkies28.K28Z003.datum821.exponent Elkies28.K28Z003.datum822.exponent Elkies28.K28Z003.datum823.exponent
    Elkies28.K28Z003.datum821.root Elkies28.K28Z003.datum822.root Elkies28.K28Z003.datum823.root
    51238 51239 51240
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum821 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum821 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum821 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum822 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum822 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum822 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum823 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum823 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum823 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51240, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142195) =
      [(51238, 2), (51239, 2), (51240, 2)])

/-- Fully split scalar CSR row 142196, above 630493. -/
theorem row_142196 : ordinaryPi (FullData.A.row (142196 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 630493) := ⟨Elkies28.K28Z003.datum824.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142196 : Fin 149155) 630493
    Elkies28.K28Z003.datum824.translatedRoot Elkies28.K28Z003.datum825.translatedRoot Elkies28.K28Z003.datum826.translatedRoot
    Elkies28.K28Z003.datum824.exponent Elkies28.K28Z003.datum825.exponent Elkies28.K28Z003.datum826.exponent
    Elkies28.K28Z003.datum824.root Elkies28.K28Z003.datum825.root Elkies28.K28Z003.datum826.root
    51241 51242 51243
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum824 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum824 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum824 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum825 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum825 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum825 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum826 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum826 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum826 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51243, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142196) =
      [(51241, 2), (51242, 2), (51243, 2)])

/-- Fully split scalar CSR row 142197, above 630523. -/
theorem row_142197 : ordinaryPi (FullData.A.row (142197 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 630523) := ⟨Elkies28.K28Z003.datum827.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142197 : Fin 149155) 630523
    Elkies28.K28Z003.datum827.translatedRoot Elkies28.K28Z003.datum828.translatedRoot Elkies28.K28Z003.datum829.translatedRoot
    Elkies28.K28Z003.datum827.exponent Elkies28.K28Z003.datum828.exponent Elkies28.K28Z003.datum829.exponent
    Elkies28.K28Z003.datum827.root Elkies28.K28Z003.datum828.root Elkies28.K28Z003.datum829.root
    51244 51245 51246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum827 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum827 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum827 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum828 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum828 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum828 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum829 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum829 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum829 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142197) =
      [(51244, 2), (51245, 2), (51246, 2)])

/-- Fully split scalar CSR row 142198, above 630677. -/
theorem row_142198 : ordinaryPi (FullData.A.row (142198 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 630677) := ⟨Elkies28.K28Z003.datum834.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142198 : Fin 149155) 630677
    Elkies28.K28Z003.datum834.translatedRoot Elkies28.K28Z003.datum835.translatedRoot Elkies28.K28Z003.datum836.translatedRoot
    Elkies28.K28Z003.datum834.exponent Elkies28.K28Z003.datum835.exponent Elkies28.K28Z003.datum836.exponent
    Elkies28.K28Z003.datum834.root Elkies28.K28Z003.datum835.root Elkies28.K28Z003.datum836.root
    51251 51252 51253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum834 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum834 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum834 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum835 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum835 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum835 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum836 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum836 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum836 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142198) =
      [(51251, 2), (51252, 2), (51253, 2)])

/-- Fully split scalar CSR row 142199, above 630701. -/
theorem row_142199 : ordinaryPi (FullData.A.row (142199 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 630701) := ⟨Elkies28.K28Z003.datum837.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142199 : Fin 149155) 630701
    Elkies28.K28Z003.datum837.translatedRoot Elkies28.K28Z003.datum838.translatedRoot Elkies28.K28Z003.datum839.translatedRoot
    Elkies28.K28Z003.datum837.exponent Elkies28.K28Z003.datum838.exponent Elkies28.K28Z003.datum839.exponent
    Elkies28.K28Z003.datum837.root Elkies28.K28Z003.datum838.root Elkies28.K28Z003.datum839.root
    51254 51255 51256
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum837 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum837 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum837 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum838 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum838 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum838 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum839 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum839 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum839 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51256, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142199) =
      [(51254, 2), (51255, 2), (51256, 2)])

/-- Fully split scalar CSR row 142200, above 630823. -/
theorem row_142200 : ordinaryPi (FullData.A.row (142200 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 630823) := ⟨Elkies28.K28Z003.datum845.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142200 : Fin 149155) 630823
    Elkies28.K28Z003.datum845.translatedRoot Elkies28.K28Z003.datum846.translatedRoot Elkies28.K28Z003.datum847.translatedRoot
    Elkies28.K28Z003.datum845.exponent Elkies28.K28Z003.datum846.exponent Elkies28.K28Z003.datum847.exponent
    Elkies28.K28Z003.datum845.root Elkies28.K28Z003.datum846.root Elkies28.K28Z003.datum847.root
    51262 51263 51264
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum845 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum845 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum845 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum846 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum846 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum846 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum847 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum847 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum847 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51264, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142200) =
      [(51262, 2), (51263, 2), (51264, 2)])

/-- Fully split scalar CSR row 142201, above 630871. -/
theorem row_142201 : ordinaryPi (FullData.A.row (142201 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 630871) := ⟨Elkies28.K28Z003.datum849.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142201 : Fin 149155) 630871
    Elkies28.K28Z003.datum849.translatedRoot Elkies28.K28Z003.datum850.translatedRoot Elkies28.K28Z003.datum851.translatedRoot
    Elkies28.K28Z003.datum849.exponent Elkies28.K28Z003.datum850.exponent Elkies28.K28Z003.datum851.exponent
    Elkies28.K28Z003.datum849.root Elkies28.K28Z003.datum850.root Elkies28.K28Z003.datum851.root
    51266 51267 51268
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum849 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum849 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum849 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum850 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum850 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum850 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum851 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum851 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum851 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51268, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142201) =
      [(51266, 2), (51267, 2), (51268, 2)])

/-- Fully split scalar CSR row 142202, above 630907. -/
theorem row_142202 : ordinaryPi (FullData.A.row (142202 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 630907) := ⟨Elkies28.K28Z003.datum853.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142202 : Fin 149155) 630907
    Elkies28.K28Z003.datum853.translatedRoot Elkies28.K28Z003.datum854.translatedRoot Elkies28.K28Z003.datum855.translatedRoot
    Elkies28.K28Z003.datum853.exponent Elkies28.K28Z003.datum854.exponent Elkies28.K28Z003.datum855.exponent
    Elkies28.K28Z003.datum853.root Elkies28.K28Z003.datum854.root Elkies28.K28Z003.datum855.root
    51270 51271 51272
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum853 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum853 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum853 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum854 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum854 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum854 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum855 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum855 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum855 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51272, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142202) =
      [(51270, 2), (51271, 2), (51272, 2)])

/-- Fully split scalar CSR row 142203, above 630919. -/
theorem row_142203 : ordinaryPi (FullData.A.row (142203 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 630919) := ⟨Elkies28.K28Z003.datum856.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142203 : Fin 149155) 630919
    Elkies28.K28Z003.datum856.translatedRoot Elkies28.K28Z003.datum857.translatedRoot Elkies28.K28Z003.datum858.translatedRoot
    Elkies28.K28Z003.datum856.exponent Elkies28.K28Z003.datum857.exponent Elkies28.K28Z003.datum858.exponent
    Elkies28.K28Z003.datum856.root Elkies28.K28Z003.datum857.root Elkies28.K28Z003.datum858.root
    51273 51274 51275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum856 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum856 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum856 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum857 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum857 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum857 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum858 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum858 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum858 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142203) =
      [(51273, 2), (51274, 2), (51275, 2)])

/-- Fully split scalar CSR row 142204, above 631013. -/
theorem row_142204 : ordinaryPi (FullData.A.row (142204 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631013) := ⟨Elkies28.K28Z003.datum861.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142204 : Fin 149155) 631013
    Elkies28.K28Z003.datum861.translatedRoot Elkies28.K28Z003.datum862.translatedRoot Elkies28.K28Z003.datum863.translatedRoot
    Elkies28.K28Z003.datum861.exponent Elkies28.K28Z003.datum862.exponent Elkies28.K28Z003.datum863.exponent
    Elkies28.K28Z003.datum861.root Elkies28.K28Z003.datum862.root Elkies28.K28Z003.datum863.root
    51278 51279 51280
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum861 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum861 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum861 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum862 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum862 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum862 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum863 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum863 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum863 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51280, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142204) =
      [(51278, 2), (51279, 2), (51280, 2)])

/-- Fully split scalar CSR row 142205, above 631039. -/
theorem row_142205 : ordinaryPi (FullData.A.row (142205 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631039) := ⟨Elkies28.K28Z003.datum864.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142205 : Fin 149155) 631039
    Elkies28.K28Z003.datum864.translatedRoot Elkies28.K28Z003.datum865.translatedRoot Elkies28.K28Z003.datum866.translatedRoot
    Elkies28.K28Z003.datum864.exponent Elkies28.K28Z003.datum865.exponent Elkies28.K28Z003.datum866.exponent
    Elkies28.K28Z003.datum864.root Elkies28.K28Z003.datum865.root Elkies28.K28Z003.datum866.root
    51281 51282 51283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum864 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum864 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum864 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum865 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum865 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum865 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum866 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum866 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum866 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142205) =
      [(51281, 2), (51282, 2), (51283, 2)])

/-- Fully split scalar CSR row 142206, above 631249. -/
theorem row_142206 : ordinaryPi (FullData.A.row (142206 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631249) := ⟨Elkies28.K28Z003.datum877.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142206 : Fin 149155) 631249
    Elkies28.K28Z003.datum877.translatedRoot Elkies28.K28Z003.datum878.translatedRoot Elkies28.K28Z003.datum879.translatedRoot
    Elkies28.K28Z003.datum877.exponent Elkies28.K28Z003.datum878.exponent Elkies28.K28Z003.datum879.exponent
    Elkies28.K28Z003.datum877.root Elkies28.K28Z003.datum878.root Elkies28.K28Z003.datum879.root
    51294 51295 51296
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum877 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum877 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum877 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum878 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum878 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum878 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum879 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum879 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum879 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51296, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142206) =
      [(51294, 2), (51295, 2), (51296, 2)])

/-- Fully split scalar CSR row 142207, above 631307. -/
theorem row_142207 : ordinaryPi (FullData.A.row (142207 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631307) := ⟨Elkies28.K28Z003.datum882.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142207 : Fin 149155) 631307
    Elkies28.K28Z003.datum882.translatedRoot Elkies28.K28Z003.datum883.translatedRoot Elkies28.K28Z003.datum884.translatedRoot
    Elkies28.K28Z003.datum882.exponent Elkies28.K28Z003.datum883.exponent Elkies28.K28Z003.datum884.exponent
    Elkies28.K28Z003.datum882.root Elkies28.K28Z003.datum883.root Elkies28.K28Z003.datum884.root
    51299 51300 51301
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum882 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum882 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum882 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum883 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum883 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum883 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum884 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum884 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum884 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51301, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142207) =
      [(51299, 2), (51300, 2), (51301, 2)])

/-- Fully split scalar CSR row 142208, above 631339. -/
theorem row_142208 : ordinaryPi (FullData.A.row (142208 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631339) := ⟨Elkies28.K28Z003.datum885.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142208 : Fin 149155) 631339
    Elkies28.K28Z003.datum885.translatedRoot Elkies28.K28Z003.datum886.translatedRoot Elkies28.K28Z003.datum887.translatedRoot
    Elkies28.K28Z003.datum885.exponent Elkies28.K28Z003.datum886.exponent Elkies28.K28Z003.datum887.exponent
    Elkies28.K28Z003.datum885.root Elkies28.K28Z003.datum886.root Elkies28.K28Z003.datum887.root
    51302 51303 51304
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum885 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum885 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum885 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum886 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum886 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum886 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum887 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum887 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum887 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51304, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142208) =
      [(51302, 2), (51303, 2), (51304, 2)])

/-- Fully split scalar CSR row 142209, above 631409. -/
theorem row_142209 : ordinaryPi (FullData.A.row (142209 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631409) := ⟨Elkies28.K28Z003.datum891.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142209 : Fin 149155) 631409
    Elkies28.K28Z003.datum891.translatedRoot Elkies28.K28Z003.datum892.translatedRoot Elkies28.K28Z003.datum893.translatedRoot
    Elkies28.K28Z003.datum891.exponent Elkies28.K28Z003.datum892.exponent Elkies28.K28Z003.datum893.exponent
    Elkies28.K28Z003.datum891.root Elkies28.K28Z003.datum892.root Elkies28.K28Z003.datum893.root
    51308 51309 51310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum891 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum891 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum891 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum892 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum892 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum892 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum893 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum893 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum893 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142209) =
      [(51308, 2), (51309, 2), (51310, 2)])

/-- Fully split scalar CSR row 142210, above 631483. -/
theorem row_142210 : ordinaryPi (FullData.A.row (142210 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631483) := ⟨Elkies28.K28Z003.datum898.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142210 : Fin 149155) 631483
    Elkies28.K28Z003.datum898.translatedRoot Elkies28.K28Z003.datum899.translatedRoot Elkies28.K28Z003.datum900.translatedRoot
    Elkies28.K28Z003.datum898.exponent Elkies28.K28Z003.datum899.exponent Elkies28.K28Z003.datum900.exponent
    Elkies28.K28Z003.datum898.root Elkies28.K28Z003.datum899.root Elkies28.K28Z003.datum900.root
    51315 51316 51317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum898 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum898 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum898 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum899 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum899 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum899 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum900 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum900 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum900 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142210) =
      [(51315, 2), (51316, 2), (51317, 2)])

/-- Fully split scalar CSR row 142211, above 631507. -/
theorem row_142211 : ordinaryPi (FullData.A.row (142211 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631507) := ⟨Elkies28.K28Z003.datum902.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142211 : Fin 149155) 631507
    Elkies28.K28Z003.datum902.translatedRoot Elkies28.K28Z003.datum903.translatedRoot Elkies28.K28Z003.datum904.translatedRoot
    Elkies28.K28Z003.datum902.exponent Elkies28.K28Z003.datum903.exponent Elkies28.K28Z003.datum904.exponent
    Elkies28.K28Z003.datum902.root Elkies28.K28Z003.datum903.root Elkies28.K28Z003.datum904.root
    51319 51320 51321
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum902 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum902 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum902 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum903 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum903 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum903 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum904 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum904 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum904 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51321, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142211) =
      [(51319, 2), (51320, 2), (51321, 2)])

/-- Fully split scalar CSR row 142212, above 631597. -/
theorem row_142212 : ordinaryPi (FullData.A.row (142212 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631597) := ⟨Elkies28.K28Z003.datum910.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142212 : Fin 149155) 631597
    Elkies28.K28Z003.datum910.translatedRoot Elkies28.K28Z003.datum911.translatedRoot Elkies28.K28Z003.datum912.translatedRoot
    Elkies28.K28Z003.datum910.exponent Elkies28.K28Z003.datum911.exponent Elkies28.K28Z003.datum912.exponent
    Elkies28.K28Z003.datum910.root Elkies28.K28Z003.datum911.root Elkies28.K28Z003.datum912.root
    51327 51328 51329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum910 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum910 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum910 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum911 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum911 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum911 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum912 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum912 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum912 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142212) =
      [(51327, 2), (51328, 2), (51329, 2)])

/-- Fully split scalar CSR row 142213, above 631643. -/
theorem row_142213 : ordinaryPi (FullData.A.row (142213 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631643) := ⟨Elkies28.K28Z003.datum914.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142213 : Fin 149155) 631643
    Elkies28.K28Z003.datum914.translatedRoot Elkies28.K28Z003.datum915.translatedRoot Elkies28.K28Z003.datum916.translatedRoot
    Elkies28.K28Z003.datum914.exponent Elkies28.K28Z003.datum915.exponent Elkies28.K28Z003.datum916.exponent
    Elkies28.K28Z003.datum914.root Elkies28.K28Z003.datum915.root Elkies28.K28Z003.datum916.root
    51331 51332 51333
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum914 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum914 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum914 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum915 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum915 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum915 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum916 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum916 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum916 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51333, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142213) =
      [(51331, 2), (51332, 2), (51333, 2)])

/-- Fully split scalar CSR row 142214, above 631681. -/
theorem row_142214 : ordinaryPi (FullData.A.row (142214 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631681) := ⟨Elkies28.K28Z003.datum918.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142214 : Fin 149155) 631681
    Elkies28.K28Z003.datum918.translatedRoot Elkies28.K28Z003.datum919.translatedRoot Elkies28.K28Z003.datum920.translatedRoot
    Elkies28.K28Z003.datum918.exponent Elkies28.K28Z003.datum919.exponent Elkies28.K28Z003.datum920.exponent
    Elkies28.K28Z003.datum918.root Elkies28.K28Z003.datum919.root Elkies28.K28Z003.datum920.root
    51335 51336 51337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum918 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum918 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum918 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum919 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum919 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum919 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum920 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum920 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum920 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142214) =
      [(51335, 2), (51336, 2), (51337, 2)])

/-- Fully split scalar CSR row 142215, above 631711. -/
theorem row_142215 : ordinaryPi (FullData.A.row (142215 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631711) := ⟨Elkies28.K28Z003.datum921.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142215 : Fin 149155) 631711
    Elkies28.K28Z003.datum921.translatedRoot Elkies28.K28Z003.datum922.translatedRoot Elkies28.K28Z003.datum923.translatedRoot
    Elkies28.K28Z003.datum921.exponent Elkies28.K28Z003.datum922.exponent Elkies28.K28Z003.datum923.exponent
    Elkies28.K28Z003.datum921.root Elkies28.K28Z003.datum922.root Elkies28.K28Z003.datum923.root
    51338 51339 51340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum921 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum921 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum921 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum922 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum922 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum922 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum923 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum923 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum923 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142215) =
      [(51338, 2), (51339, 2), (51340, 2)])

/-- Fully split scalar CSR row 142216, above 631723. -/
theorem row_142216 : ordinaryPi (FullData.A.row (142216 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631723) := ⟨Elkies28.K28Z003.datum924.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142216 : Fin 149155) 631723
    Elkies28.K28Z003.datum924.translatedRoot Elkies28.K28Z003.datum925.translatedRoot Elkies28.K28Z003.datum926.translatedRoot
    Elkies28.K28Z003.datum924.exponent Elkies28.K28Z003.datum925.exponent Elkies28.K28Z003.datum926.exponent
    Elkies28.K28Z003.datum924.root Elkies28.K28Z003.datum925.root Elkies28.K28Z003.datum926.root
    51341 51342 51343
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum924 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum924 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum924 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum925 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum925 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum925 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum926 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum926 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum926 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51343, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142216) =
      [(51341, 2), (51342, 2), (51343, 2)])

/-- Fully split scalar CSR row 142217, above 631739. -/
theorem row_142217 : ordinaryPi (FullData.A.row (142217 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631739) := ⟨Elkies28.K28Z003.datum928.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142217 : Fin 149155) 631739
    Elkies28.K28Z003.datum928.translatedRoot Elkies28.K28Z003.datum929.translatedRoot Elkies28.K28Z003.datum930.translatedRoot
    Elkies28.K28Z003.datum928.exponent Elkies28.K28Z003.datum929.exponent Elkies28.K28Z003.datum930.exponent
    Elkies28.K28Z003.datum928.root Elkies28.K28Z003.datum929.root Elkies28.K28Z003.datum930.root
    51345 51346 51347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum928 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum928 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum928 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum929 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum929 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum929 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum930 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum930 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum930 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142217) =
      [(51345, 2), (51346, 2), (51347, 2)])

/-- Fully split scalar CSR row 142218, above 631853. -/
theorem row_142218 : ordinaryPi (FullData.A.row (142218 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631853) := ⟨Elkies28.K28Z003.datum936.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142218 : Fin 149155) 631853
    Elkies28.K28Z003.datum936.translatedRoot Elkies28.K28Z003.datum937.translatedRoot Elkies28.K28Z003.datum938.translatedRoot
    Elkies28.K28Z003.datum936.exponent Elkies28.K28Z003.datum937.exponent Elkies28.K28Z003.datum938.exponent
    Elkies28.K28Z003.datum936.root Elkies28.K28Z003.datum937.root Elkies28.K28Z003.datum938.root
    51353 51354 51355
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum936 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum936 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum936 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum937 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum937 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum937 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum938 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum938 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum938 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51355, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142218) =
      [(51353, 2), (51354, 2), (51355, 2)])

/-- Fully split scalar CSR row 142219, above 631931. -/
theorem row_142219 : ordinaryPi (FullData.A.row (142219 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631931) := ⟨Elkies28.K28Z003.datum943.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142219 : Fin 149155) 631931
    Elkies28.K28Z003.datum943.translatedRoot Elkies28.K28Z003.datum944.translatedRoot Elkies28.K28Z003.datum945.translatedRoot
    Elkies28.K28Z003.datum943.exponent Elkies28.K28Z003.datum944.exponent Elkies28.K28Z003.datum945.exponent
    Elkies28.K28Z003.datum943.root Elkies28.K28Z003.datum944.root Elkies28.K28Z003.datum945.root
    51360 51361 51362
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum943 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum943 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum943 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum944 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum944 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum944 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum945 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum945 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum945 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51362, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142219) =
      [(51360, 2), (51361, 2), (51362, 2)])

/-- Fully split scalar CSR row 142220, above 631979. -/
theorem row_142220 : ordinaryPi (FullData.A.row (142220 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 631979) := ⟨Elkies28.K28Z003.datum947.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142220 : Fin 149155) 631979
    Elkies28.K28Z003.datum947.translatedRoot Elkies28.K28Z003.datum948.translatedRoot Elkies28.K28Z003.datum949.translatedRoot
    Elkies28.K28Z003.datum947.exponent Elkies28.K28Z003.datum948.exponent Elkies28.K28Z003.datum949.exponent
    Elkies28.K28Z003.datum947.root Elkies28.K28Z003.datum948.root Elkies28.K28Z003.datum949.root
    51364 51365 51366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum947 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum947 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum947 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum948 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum948 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum948 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum949 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum949 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum949 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142220) =
      [(51364, 2), (51365, 2), (51366, 2)])

/-- Fully split scalar CSR row 142221, above 632029. -/
theorem row_142221 : ordinaryPi (FullData.A.row (142221 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 632029) := ⟨Elkies28.K28Z003.datum953.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142221 : Fin 149155) 632029
    Elkies28.K28Z003.datum953.translatedRoot Elkies28.K28Z003.datum954.translatedRoot Elkies28.K28Z003.datum955.translatedRoot
    Elkies28.K28Z003.datum953.exponent Elkies28.K28Z003.datum954.exponent Elkies28.K28Z003.datum955.exponent
    Elkies28.K28Z003.datum953.root Elkies28.K28Z003.datum954.root Elkies28.K28Z003.datum955.root
    51370 51371 51372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum953 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum953 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum953 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum954 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum954 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum954 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum955 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum955 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum955 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142221) =
      [(51370, 2), (51371, 2), (51372, 2)])

/-- Fully split scalar CSR row 142222, above 632041. -/
theorem row_142222 : ordinaryPi (FullData.A.row (142222 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 632041) := ⟨Elkies28.K28Z003.datum956.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142222 : Fin 149155) 632041
    Elkies28.K28Z003.datum956.translatedRoot Elkies28.K28Z003.datum957.translatedRoot Elkies28.K28Z003.datum958.translatedRoot
    Elkies28.K28Z003.datum956.exponent Elkies28.K28Z003.datum957.exponent Elkies28.K28Z003.datum958.exponent
    Elkies28.K28Z003.datum956.root Elkies28.K28Z003.datum957.root Elkies28.K28Z003.datum958.root
    51373 51374 51375
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum956 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum956 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum956 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum957 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum957 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum957 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum958 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum958 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum958 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51375, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142222) =
      [(51373, 2), (51374, 2), (51375, 2)])

/-- Fully split scalar CSR row 142223, above 632141. -/
theorem row_142223 : ordinaryPi (FullData.A.row (142223 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 632141) := ⟨Elkies28.K28Z003.datum961.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142223 : Fin 149155) 632141
    Elkies28.K28Z003.datum961.translatedRoot Elkies28.K28Z003.datum962.translatedRoot Elkies28.K28Z003.datum963.translatedRoot
    Elkies28.K28Z003.datum961.exponent Elkies28.K28Z003.datum962.exponent Elkies28.K28Z003.datum963.exponent
    Elkies28.K28Z003.datum961.root Elkies28.K28Z003.datum962.root Elkies28.K28Z003.datum963.root
    51378 51379 51380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum961 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum961 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum961 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum962 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum962 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum962 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum963 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum963 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum963 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142223) =
      [(51378, 2), (51379, 2), (51380, 2)])

/-- Fully split scalar CSR row 142224, above 632251. -/
theorem row_142224 : ordinaryPi (FullData.A.row (142224 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 632251) := ⟨Elkies28.K28Z003.datum970.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142224 : Fin 149155) 632251
    Elkies28.K28Z003.datum970.translatedRoot Elkies28.K28Z003.datum971.translatedRoot Elkies28.K28Z003.datum972.translatedRoot
    Elkies28.K28Z003.datum970.exponent Elkies28.K28Z003.datum971.exponent Elkies28.K28Z003.datum972.exponent
    Elkies28.K28Z003.datum970.root Elkies28.K28Z003.datum971.root Elkies28.K28Z003.datum972.root
    51387 51388 51389
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum970 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum970 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum970 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum971 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum971 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum971 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum972 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum972 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum972 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51389, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142224) =
      [(51387, 2), (51388, 2), (51389, 2)])

/-- Fully split scalar CSR row 142225, above 632323. -/
theorem row_142225 : ordinaryPi (FullData.A.row (142225 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 632323) := ⟨Elkies28.K28Z003.datum973.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142225 : Fin 149155) 632323
    Elkies28.K28Z003.datum973.translatedRoot Elkies28.K28Z003.datum974.translatedRoot Elkies28.K28Z003.datum975.translatedRoot
    Elkies28.K28Z003.datum973.exponent Elkies28.K28Z003.datum974.exponent Elkies28.K28Z003.datum975.exponent
    Elkies28.K28Z003.datum973.root Elkies28.K28Z003.datum974.root Elkies28.K28Z003.datum975.root
    51390 51391 51392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum973 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum973 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum973 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum974 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum974 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum974 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum975 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum975 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum975 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142225) =
      [(51390, 2), (51391, 2), (51392, 2)])

/-- Fully split scalar CSR row 142226, above 632329. -/
theorem row_142226 : ordinaryPi (FullData.A.row (142226 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 632329) := ⟨Elkies28.K28Z003.datum977.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142226 : Fin 149155) 632329
    Elkies28.K28Z003.datum977.translatedRoot Elkies28.K28Z003.datum978.translatedRoot Elkies28.K28Z003.datum979.translatedRoot
    Elkies28.K28Z003.datum977.exponent Elkies28.K28Z003.datum978.exponent Elkies28.K28Z003.datum979.exponent
    Elkies28.K28Z003.datum977.root Elkies28.K28Z003.datum978.root Elkies28.K28Z003.datum979.root
    51394 51395 51396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum977 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum977 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum977 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum978 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum978 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum978 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum979 ∈ Elkies28.K28C256.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum979 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum979 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142226) =
      [(51394, 2), (51395, 2), (51396, 2)])

/-- Fully split scalar CSR row 142227, above 632393. -/
theorem row_142227 : ordinaryPi (FullData.A.row (142227 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 632393) := ⟨Elkies28.K28Z003.datum984.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142227 : Fin 149155) 632393
    Elkies28.K28Z003.datum984.translatedRoot Elkies28.K28Z003.datum985.translatedRoot Elkies28.K28Z003.datum986.translatedRoot
    Elkies28.K28Z003.datum984.exponent Elkies28.K28Z003.datum985.exponent Elkies28.K28Z003.datum986.exponent
    Elkies28.K28Z003.datum984.root Elkies28.K28Z003.datum985.root Elkies28.K28Z003.datum986.root
    51401 51402 51403
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum984 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum984 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum984 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum985 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum985 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum985 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum986 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum986 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum986 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51403, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142227) =
      [(51401, 2), (51402, 2), (51403, 2)])

/-- Fully split scalar CSR row 142228, above 632591. -/
theorem row_142228 : ordinaryPi (FullData.A.row (142228 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 632591) := ⟨Elkies28.K28Z003.datum993.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142228 : Fin 149155) 632591
    Elkies28.K28Z003.datum993.translatedRoot Elkies28.K28Z003.datum994.translatedRoot Elkies28.K28Z003.datum995.translatedRoot
    Elkies28.K28Z003.datum993.exponent Elkies28.K28Z003.datum994.exponent Elkies28.K28Z003.datum995.exponent
    Elkies28.K28Z003.datum993.root Elkies28.K28Z003.datum994.root Elkies28.K28Z003.datum995.root
    51410 51411 51412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum993 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum993 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum993 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum994 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum994 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum994 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum995 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum995 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum995 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142228) =
      [(51410, 2), (51411, 2), (51412, 2)])

/-- Fully split scalar CSR row 142229, above 632669. -/
theorem row_142229 : ordinaryPi (FullData.A.row (142229 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 632669) := ⟨Elkies28.K28Z003.datum999.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142229 : Fin 149155) 632669
    Elkies28.K28Z003.datum999.translatedRoot Elkies28.K28Z004.datum000.translatedRoot Elkies28.K28Z004.datum001.translatedRoot
    Elkies28.K28Z003.datum999.exponent Elkies28.K28Z004.datum000.exponent Elkies28.K28Z004.datum001.exponent
    Elkies28.K28Z003.datum999.root Elkies28.K28Z004.datum000.root Elkies28.K28Z004.datum001.root
    51416 51417 51418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum999 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum999 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum999 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum000 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum000 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum000 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum001 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum001 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum001 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142229) =
      [(51416, 2), (51417, 2), (51418, 2)])

/-- Fully split scalar CSR row 142230, above 632699. -/
theorem row_142230 : ordinaryPi (FullData.A.row (142230 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 632699) := ⟨Elkies28.K28Z004.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142230 : Fin 149155) 632699
    Elkies28.K28Z004.datum002.translatedRoot Elkies28.K28Z004.datum003.translatedRoot Elkies28.K28Z004.datum004.translatedRoot
    Elkies28.K28Z004.datum002.exponent Elkies28.K28Z004.datum003.exponent Elkies28.K28Z004.datum004.exponent
    Elkies28.K28Z004.datum002.root Elkies28.K28Z004.datum003.root Elkies28.K28Z004.datum004.root
    51419 51420 51421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum002 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum002 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum002 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum003 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum003 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum003 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum004 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum004 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum004 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142230) =
      [(51419, 2), (51420, 2), (51421, 2)])

/-- Fully split scalar CSR row 142231, above 632717. -/
theorem row_142231 : ordinaryPi (FullData.A.row (142231 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 632717) := ⟨Elkies28.K28Z004.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142231 : Fin 149155) 632717
    Elkies28.K28Z004.datum006.translatedRoot Elkies28.K28Z004.datum007.translatedRoot Elkies28.K28Z004.datum008.translatedRoot
    Elkies28.K28Z004.datum006.exponent Elkies28.K28Z004.datum007.exponent Elkies28.K28Z004.datum008.exponent
    Elkies28.K28Z004.datum006.root Elkies28.K28Z004.datum007.root Elkies28.K28Z004.datum008.root
    51423 51424 51425
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum006 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum006 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum006 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum007 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum007 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum007 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum008 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum008 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum008 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51425, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142231) =
      [(51423, 2), (51424, 2), (51425, 2)])

/-- Fully split scalar CSR row 142232, above 632743. -/
theorem row_142232 : ordinaryPi (FullData.A.row (142232 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 632743) := ⟨Elkies28.K28Z004.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142232 : Fin 149155) 632743
    Elkies28.K28Z004.datum009.translatedRoot Elkies28.K28Z004.datum010.translatedRoot Elkies28.K28Z004.datum011.translatedRoot
    Elkies28.K28Z004.datum009.exponent Elkies28.K28Z004.datum010.exponent Elkies28.K28Z004.datum011.exponent
    Elkies28.K28Z004.datum009.root Elkies28.K28Z004.datum010.root Elkies28.K28Z004.datum011.root
    51426 51427 51428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum009 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum009 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum009 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum010 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum010 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum010 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum011 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum011 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum011 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142232) =
      [(51426, 2), (51427, 2), (51428, 2)])

/-- Fully split scalar CSR row 142233, above 632843. -/
theorem row_142233 : ordinaryPi (FullData.A.row (142233 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 632843) := ⟨Elkies28.K28Z004.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142233 : Fin 149155) 632843
    Elkies28.K28Z004.datum013.translatedRoot Elkies28.K28Z004.datum014.translatedRoot Elkies28.K28Z004.datum015.translatedRoot
    Elkies28.K28Z004.datum013.exponent Elkies28.K28Z004.datum014.exponent Elkies28.K28Z004.datum015.exponent
    Elkies28.K28Z004.datum013.root Elkies28.K28Z004.datum014.root Elkies28.K28Z004.datum015.root
    51430 51431 51432
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum013 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum013 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum013 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum014 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum014 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum014 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum015 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum015 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum015 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51432, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142233) =
      [(51430, 2), (51431, 2), (51432, 2)])

/-- Fully split scalar CSR row 142234, above 633037. -/
theorem row_142234 : ordinaryPi (FullData.A.row (142234 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 633037) := ⟨Elkies28.K28Z004.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142234 : Fin 149155) 633037
    Elkies28.K28Z004.datum024.translatedRoot Elkies28.K28Z004.datum025.translatedRoot Elkies28.K28Z004.datum026.translatedRoot
    Elkies28.K28Z004.datum024.exponent Elkies28.K28Z004.datum025.exponent Elkies28.K28Z004.datum026.exponent
    Elkies28.K28Z004.datum024.root Elkies28.K28Z004.datum025.root Elkies28.K28Z004.datum026.root
    51441 51442 51443
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum024 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum024 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum024 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum025 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum025 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum025 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum026 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum026 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum026 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51443, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142234) =
      [(51441, 2), (51442, 2), (51443, 2)])

/-- Fully split scalar CSR row 142235, above 633209. -/
theorem row_142235 : ordinaryPi (FullData.A.row (142235 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 633209) := ⟨Elkies28.K28Z004.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142235 : Fin 149155) 633209
    Elkies28.K28Z004.datum032.translatedRoot Elkies28.K28Z004.datum033.translatedRoot Elkies28.K28Z004.datum034.translatedRoot
    Elkies28.K28Z004.datum032.exponent Elkies28.K28Z004.datum033.exponent Elkies28.K28Z004.datum034.exponent
    Elkies28.K28Z004.datum032.root Elkies28.K28Z004.datum033.root Elkies28.K28Z004.datum034.root
    51449 51450 51451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum032 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum032 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum032 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum033 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum033 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum033 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum034 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum034 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum034 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142235) =
      [(51449, 2), (51450, 2), (51451, 2)])

/-- Fully split scalar CSR row 142236, above 633263. -/
theorem row_142236 : ordinaryPi (FullData.A.row (142236 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 633263) := ⟨Elkies28.K28Z004.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142236 : Fin 149155) 633263
    Elkies28.K28Z004.datum036.translatedRoot Elkies28.K28Z004.datum037.translatedRoot Elkies28.K28Z004.datum038.translatedRoot
    Elkies28.K28Z004.datum036.exponent Elkies28.K28Z004.datum037.exponent Elkies28.K28Z004.datum038.exponent
    Elkies28.K28Z004.datum036.root Elkies28.K28Z004.datum037.root Elkies28.K28Z004.datum038.root
    51453 51454 51455
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum036 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum036 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum036 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum037 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum037 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum037 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum038 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum038 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum038 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51455, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142236) =
      [(51453, 2), (51454, 2), (51455, 2)])

/-- Fully split scalar CSR row 142237, above 633271. -/
theorem row_142237 : ordinaryPi (FullData.A.row (142237 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 633271) := ⟨Elkies28.K28Z004.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142237 : Fin 149155) 633271
    Elkies28.K28Z004.datum039.translatedRoot Elkies28.K28Z004.datum040.translatedRoot Elkies28.K28Z004.datum041.translatedRoot
    Elkies28.K28Z004.datum039.exponent Elkies28.K28Z004.datum040.exponent Elkies28.K28Z004.datum041.exponent
    Elkies28.K28Z004.datum039.root Elkies28.K28Z004.datum040.root Elkies28.K28Z004.datum041.root
    51456 51457 51458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum039 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum039 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum039 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum040 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum040 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum040 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum041 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum041 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum041 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142237) =
      [(51456, 2), (51457, 2), (51458, 2)])

/-- Fully split scalar CSR row 142238, above 633497. -/
theorem row_142238 : ordinaryPi (FullData.A.row (142238 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 633497) := ⟨Elkies28.K28Z004.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142238 : Fin 149155) 633497
    Elkies28.K28Z004.datum052.translatedRoot Elkies28.K28Z004.datum053.translatedRoot Elkies28.K28Z004.datum054.translatedRoot
    Elkies28.K28Z004.datum052.exponent Elkies28.K28Z004.datum053.exponent Elkies28.K28Z004.datum054.exponent
    Elkies28.K28Z004.datum052.root Elkies28.K28Z004.datum053.root Elkies28.K28Z004.datum054.root
    51469 51470 51471
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum052 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum052 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum052 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum053 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum053 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum053 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum054 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum054 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum054 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51471, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142238) =
      [(51469, 2), (51470, 2), (51471, 2)])

/-- Fully split scalar CSR row 142239, above 633739. -/
theorem row_142239 : ordinaryPi (FullData.A.row (142239 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 633739) := ⟨Elkies28.K28Z004.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142239 : Fin 149155) 633739
    Elkies28.K28Z004.datum060.translatedRoot Elkies28.K28Z004.datum061.translatedRoot Elkies28.K28Z004.datum062.translatedRoot
    Elkies28.K28Z004.datum060.exponent Elkies28.K28Z004.datum061.exponent Elkies28.K28Z004.datum062.exponent
    Elkies28.K28Z004.datum060.root Elkies28.K28Z004.datum061.root Elkies28.K28Z004.datum062.root
    51477 51478 51479
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum060 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum060 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum060 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum061 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum061 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum061 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum062 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum062 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum062 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51479, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142239) =
      [(51477, 2), (51478, 2), (51479, 2)])

/-- Fully split scalar CSR row 142240, above 633751. -/
theorem row_142240 : ordinaryPi (FullData.A.row (142240 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 633751) := ⟨Elkies28.K28Z004.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142240 : Fin 149155) 633751
    Elkies28.K28Z004.datum063.translatedRoot Elkies28.K28Z004.datum064.translatedRoot Elkies28.K28Z004.datum065.translatedRoot
    Elkies28.K28Z004.datum063.exponent Elkies28.K28Z004.datum064.exponent Elkies28.K28Z004.datum065.exponent
    Elkies28.K28Z004.datum063.root Elkies28.K28Z004.datum064.root Elkies28.K28Z004.datum065.root
    51480 51481 51482
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum063 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum063 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum063 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum064 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum064 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum064 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum065 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum065 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum065 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51482, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142240) =
      [(51480, 2), (51481, 2), (51482, 2)])

/-- Fully split scalar CSR row 142241, above 633883. -/
theorem row_142241 : ordinaryPi (FullData.A.row (142241 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 633883) := ⟨Elkies28.K28Z004.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142241 : Fin 149155) 633883
    Elkies28.K28Z004.datum075.translatedRoot Elkies28.K28Z004.datum076.translatedRoot Elkies28.K28Z004.datum077.translatedRoot
    Elkies28.K28Z004.datum075.exponent Elkies28.K28Z004.datum076.exponent Elkies28.K28Z004.datum077.exponent
    Elkies28.K28Z004.datum075.root Elkies28.K28Z004.datum076.root Elkies28.K28Z004.datum077.root
    51492 51493 51494
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum075 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum075 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum075 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum076 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum076 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum076 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum077 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum077 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum077 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51494, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142241) =
      [(51492, 2), (51493, 2), (51494, 2)])

/-- Fully split scalar CSR row 142242, above 634079. -/
theorem row_142242 : ordinaryPi (FullData.A.row (142242 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 634079) := ⟨Elkies28.K28Z004.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142242 : Fin 149155) 634079
    Elkies28.K28Z004.datum084.translatedRoot Elkies28.K28Z004.datum085.translatedRoot Elkies28.K28Z004.datum086.translatedRoot
    Elkies28.K28Z004.datum084.exponent Elkies28.K28Z004.datum085.exponent Elkies28.K28Z004.datum086.exponent
    Elkies28.K28Z004.datum084.root Elkies28.K28Z004.datum085.root Elkies28.K28Z004.datum086.root
    51501 51502 51503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum084 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum084 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum084 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum085 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum085 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum085 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum086 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum086 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum086 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142242) =
      [(51501, 2), (51502, 2), (51503, 2)])

/-- Fully split scalar CSR row 142243, above 634177. -/
theorem row_142243 : ordinaryPi (FullData.A.row (142243 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 634177) := ⟨Elkies28.K28Z004.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142243 : Fin 149155) 634177
    Elkies28.K28Z004.datum091.translatedRoot Elkies28.K28Z004.datum092.translatedRoot Elkies28.K28Z004.datum093.translatedRoot
    Elkies28.K28Z004.datum091.exponent Elkies28.K28Z004.datum092.exponent Elkies28.K28Z004.datum093.exponent
    Elkies28.K28Z004.datum091.root Elkies28.K28Z004.datum092.root Elkies28.K28Z004.datum093.root
    51508 51509 51510
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum091 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum091 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum091 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum092 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum092 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum092 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum093 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum093 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum093 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51510, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142243) =
      [(51508, 2), (51509, 2), (51510, 2)])

/-- Fully split scalar CSR row 142244, above 634301. -/
theorem row_142244 : ordinaryPi (FullData.A.row (142244 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 634301) := ⟨Elkies28.K28Z004.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142244 : Fin 149155) 634301
    Elkies28.K28Z004.datum102.translatedRoot Elkies28.K28Z004.datum103.translatedRoot Elkies28.K28Z004.datum104.translatedRoot
    Elkies28.K28Z004.datum102.exponent Elkies28.K28Z004.datum103.exponent Elkies28.K28Z004.datum104.exponent
    Elkies28.K28Z004.datum102.root Elkies28.K28Z004.datum103.root Elkies28.K28Z004.datum104.root
    51519 51520 51521
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum102 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum102 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum102 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum103 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum103 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum103 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum104 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum104 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum104 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51521, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142244) =
      [(51519, 2), (51520, 2), (51521, 2)])

/-- Fully split scalar CSR row 142245, above 634307. -/
theorem row_142245 : ordinaryPi (FullData.A.row (142245 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 634307) := ⟨Elkies28.K28Z004.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142245 : Fin 149155) 634307
    Elkies28.K28Z004.datum105.translatedRoot Elkies28.K28Z004.datum106.translatedRoot Elkies28.K28Z004.datum107.translatedRoot
    Elkies28.K28Z004.datum105.exponent Elkies28.K28Z004.datum106.exponent Elkies28.K28Z004.datum107.exponent
    Elkies28.K28Z004.datum105.root Elkies28.K28Z004.datum106.root Elkies28.K28Z004.datum107.root
    51522 51523 51524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum105 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum105 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum105 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum106 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum106 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum106 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum107 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum107 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum107 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142245) =
      [(51522, 2), (51523, 2), (51524, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
