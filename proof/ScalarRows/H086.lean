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
/-- Fully split scalar CSR row 142246, above 634313. -/
theorem row_142246 : ordinaryPi (FullData.A.row (142246 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 634313) := ⟨Elkies28.K28Z004.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142246 : Fin 149155) 634313
    Elkies28.K28Z004.datum108.translatedRoot Elkies28.K28Z004.datum109.translatedRoot Elkies28.K28Z004.datum110.translatedRoot
    Elkies28.K28Z004.datum108.exponent Elkies28.K28Z004.datum109.exponent Elkies28.K28Z004.datum110.exponent
    Elkies28.K28Z004.datum108.root Elkies28.K28Z004.datum109.root Elkies28.K28Z004.datum110.root
    51525 51526 51527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum108 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum108 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum108 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum109 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum109 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum109 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum110 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum110 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum110 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142246) =
      [(51525, 2), (51526, 2), (51527, 2)])

/-- Fully split scalar CSR row 142247, above 634367. -/
theorem row_142247 : ordinaryPi (FullData.A.row (142247 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 634367) := ⟨Elkies28.K28Z004.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142247 : Fin 149155) 634367
    Elkies28.K28Z004.datum114.translatedRoot Elkies28.K28Z004.datum115.translatedRoot Elkies28.K28Z004.datum116.translatedRoot
    Elkies28.K28Z004.datum114.exponent Elkies28.K28Z004.datum115.exponent Elkies28.K28Z004.datum116.exponent
    Elkies28.K28Z004.datum114.root Elkies28.K28Z004.datum115.root Elkies28.K28Z004.datum116.root
    51531 51532 51533
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum114 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum114 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum114 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum115 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum115 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum115 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum116 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum116 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum116 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51533, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142247) =
      [(51531, 2), (51532, 2), (51533, 2)])

/-- Fully split scalar CSR row 142248, above 634373. -/
theorem row_142248 : ordinaryPi (FullData.A.row (142248 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 634373) := ⟨Elkies28.K28Z004.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142248 : Fin 149155) 634373
    Elkies28.K28Z004.datum117.translatedRoot Elkies28.K28Z004.datum118.translatedRoot Elkies28.K28Z004.datum119.translatedRoot
    Elkies28.K28Z004.datum117.exponent Elkies28.K28Z004.datum118.exponent Elkies28.K28Z004.datum119.exponent
    Elkies28.K28Z004.datum117.root Elkies28.K28Z004.datum118.root Elkies28.K28Z004.datum119.root
    51534 51535 51536
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum117 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum117 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum117 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum118 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum118 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum118 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum119 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum119 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum119 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51536, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142248) =
      [(51534, 2), (51535, 2), (51536, 2)])

/-- Fully split scalar CSR row 142249, above 634397. -/
theorem row_142249 : ordinaryPi (FullData.A.row (142249 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 634397) := ⟨Elkies28.K28Z004.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142249 : Fin 149155) 634397
    Elkies28.K28Z004.datum120.translatedRoot Elkies28.K28Z004.datum121.translatedRoot Elkies28.K28Z004.datum122.translatedRoot
    Elkies28.K28Z004.datum120.exponent Elkies28.K28Z004.datum121.exponent Elkies28.K28Z004.datum122.exponent
    Elkies28.K28Z004.datum120.root Elkies28.K28Z004.datum121.root Elkies28.K28Z004.datum122.root
    51537 51538 51539
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum120 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum120 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum120 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum121 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum121 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum121 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum122 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum122 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum122 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51539, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142249) =
      [(51537, 2), (51538, 2), (51539, 2)])

/-- Fully split scalar CSR row 142250, above 634471. -/
theorem row_142250 : ordinaryPi (FullData.A.row (142250 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 634471) := ⟨Elkies28.K28Z004.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142250 : Fin 149155) 634471
    Elkies28.K28Z004.datum124.translatedRoot Elkies28.K28Z004.datum125.translatedRoot Elkies28.K28Z004.datum126.translatedRoot
    Elkies28.K28Z004.datum124.exponent Elkies28.K28Z004.datum125.exponent Elkies28.K28Z004.datum126.exponent
    Elkies28.K28Z004.datum124.root Elkies28.K28Z004.datum125.root Elkies28.K28Z004.datum126.root
    51541 51542 51543
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum124 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum124 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum124 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum125 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum125 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum125 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum126 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum126 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum126 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51543, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142250) =
      [(51541, 2), (51542, 2), (51543, 2)])

/-- Fully split scalar CSR row 142251, above 634519. -/
theorem row_142251 : ordinaryPi (FullData.A.row (142251 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 634519) := ⟨Elkies28.K28Z004.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142251 : Fin 149155) 634519
    Elkies28.K28Z004.datum128.translatedRoot Elkies28.K28Z004.datum129.translatedRoot Elkies28.K28Z004.datum130.translatedRoot
    Elkies28.K28Z004.datum128.exponent Elkies28.K28Z004.datum129.exponent Elkies28.K28Z004.datum130.exponent
    Elkies28.K28Z004.datum128.root Elkies28.K28Z004.datum129.root Elkies28.K28Z004.datum130.root
    51545 51546 51547
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum128 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum128 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum128 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum129 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum129 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum129 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum130 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum130 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum130 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51547, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142251) =
      [(51545, 2), (51546, 2), (51547, 2)])

/-- Fully split scalar CSR row 142252, above 634541. -/
theorem row_142252 : ordinaryPi (FullData.A.row (142252 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 634541) := ⟨Elkies28.K28Z004.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142252 : Fin 149155) 634541
    Elkies28.K28Z004.datum131.translatedRoot Elkies28.K28Z004.datum132.translatedRoot Elkies28.K28Z004.datum133.translatedRoot
    Elkies28.K28Z004.datum131.exponent Elkies28.K28Z004.datum132.exponent Elkies28.K28Z004.datum133.exponent
    Elkies28.K28Z004.datum131.root Elkies28.K28Z004.datum132.root Elkies28.K28Z004.datum133.root
    51548 51549 51550
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum131 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum131 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum131 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum132 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum132 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum132 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum133 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum133 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum133 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51550, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142252) =
      [(51548, 2), (51549, 2), (51550, 2)])

/-- Fully split scalar CSR row 142253, above 634741. -/
theorem row_142253 : ordinaryPi (FullData.A.row (142253 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 634741) := ⟨Elkies28.K28Z004.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142253 : Fin 149155) 634741
    Elkies28.K28Z004.datum144.translatedRoot Elkies28.K28Z004.datum145.translatedRoot Elkies28.K28Z004.datum146.translatedRoot
    Elkies28.K28Z004.datum144.exponent Elkies28.K28Z004.datum145.exponent Elkies28.K28Z004.datum146.exponent
    Elkies28.K28Z004.datum144.root Elkies28.K28Z004.datum145.root Elkies28.K28Z004.datum146.root
    51561 51562 51563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum144 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum144 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum144 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum145 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum145 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum145 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum146 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum146 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum146 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142253) =
      [(51561, 2), (51562, 2), (51563, 2)])

/-- Fully split scalar CSR row 142254, above 634747. -/
theorem row_142254 : ordinaryPi (FullData.A.row (142254 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 634747) := ⟨Elkies28.K28Z004.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142254 : Fin 149155) 634747
    Elkies28.K28Z004.datum147.translatedRoot Elkies28.K28Z004.datum148.translatedRoot Elkies28.K28Z004.datum149.translatedRoot
    Elkies28.K28Z004.datum147.exponent Elkies28.K28Z004.datum148.exponent Elkies28.K28Z004.datum149.exponent
    Elkies28.K28Z004.datum147.root Elkies28.K28Z004.datum148.root Elkies28.K28Z004.datum149.root
    51564 51565 51566
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum147 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum147 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum147 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum148 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum148 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum148 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum149 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum149 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum149 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51566, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142254) =
      [(51564, 2), (51565, 2), (51566, 2)])

/-- Fully split scalar CSR row 142255, above 634807. -/
theorem row_142255 : ordinaryPi (FullData.A.row (142255 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 634807) := ⟨Elkies28.K28Z004.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142255 : Fin 149155) 634807
    Elkies28.K28Z004.datum153.translatedRoot Elkies28.K28Z004.datum154.translatedRoot Elkies28.K28Z004.datum155.translatedRoot
    Elkies28.K28Z004.datum153.exponent Elkies28.K28Z004.datum154.exponent Elkies28.K28Z004.datum155.exponent
    Elkies28.K28Z004.datum153.root Elkies28.K28Z004.datum154.root Elkies28.K28Z004.datum155.root
    51570 51571 51572
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum153 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum153 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum153 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum154 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum154 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum154 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum155 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum155 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum155 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51572, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142255) =
      [(51570, 2), (51571, 2), (51572, 2)])

/-- Fully split scalar CSR row 142256, above 634979. -/
theorem row_142256 : ordinaryPi (FullData.A.row (142256 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 634979) := ⟨Elkies28.K28Z004.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142256 : Fin 149155) 634979
    Elkies28.K28Z004.datum169.translatedRoot Elkies28.K28Z004.datum170.translatedRoot Elkies28.K28Z004.datum171.translatedRoot
    Elkies28.K28Z004.datum169.exponent Elkies28.K28Z004.datum170.exponent Elkies28.K28Z004.datum171.exponent
    Elkies28.K28Z004.datum169.root Elkies28.K28Z004.datum170.root Elkies28.K28Z004.datum171.root
    51586 51587 51588
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum169 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum169 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum169 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum170 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum170 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum170 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum171 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum171 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum171 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51588, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142256) =
      [(51586, 2), (51587, 2), (51588, 2)])

/-- Fully split scalar CSR row 142257, above 635197. -/
theorem row_142257 : ordinaryPi (FullData.A.row (142257 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635197) := ⟨Elkies28.K28Z004.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142257 : Fin 149155) 635197
    Elkies28.K28Z004.datum177.translatedRoot Elkies28.K28Z004.datum178.translatedRoot Elkies28.K28Z004.datum179.translatedRoot
    Elkies28.K28Z004.datum177.exponent Elkies28.K28Z004.datum178.exponent Elkies28.K28Z004.datum179.exponent
    Elkies28.K28Z004.datum177.root Elkies28.K28Z004.datum178.root Elkies28.K28Z004.datum179.root
    51594 51595 51596
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum177 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum177 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum177 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum178 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum178 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum178 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum179 ∈ Elkies28.K28C257.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum179 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum179 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51596, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142257) =
      [(51594, 2), (51595, 2), (51596, 2)])

/-- Fully split scalar CSR row 142258, above 635279. -/
theorem row_142258 : ordinaryPi (FullData.A.row (142258 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635279) := ⟨Elkies28.K28Z004.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142258 : Fin 149155) 635279
    Elkies28.K28Z004.datum184.translatedRoot Elkies28.K28Z004.datum185.translatedRoot Elkies28.K28Z004.datum186.translatedRoot
    Elkies28.K28Z004.datum184.exponent Elkies28.K28Z004.datum185.exponent Elkies28.K28Z004.datum186.exponent
    Elkies28.K28Z004.datum184.root Elkies28.K28Z004.datum185.root Elkies28.K28Z004.datum186.root
    51601 51602 51603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum184 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum184 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum184 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum185 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum185 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum185 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum186 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum186 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum186 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142258) =
      [(51601, 2), (51602, 2), (51603, 2)])

/-- Fully split scalar CSR row 142259, above 635287. -/
theorem row_142259 : ordinaryPi (FullData.A.row (142259 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635287) := ⟨Elkies28.K28Z004.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142259 : Fin 149155) 635287
    Elkies28.K28Z004.datum187.translatedRoot Elkies28.K28Z004.datum188.translatedRoot Elkies28.K28Z004.datum189.translatedRoot
    Elkies28.K28Z004.datum187.exponent Elkies28.K28Z004.datum188.exponent Elkies28.K28Z004.datum189.exponent
    Elkies28.K28Z004.datum187.root Elkies28.K28Z004.datum188.root Elkies28.K28Z004.datum189.root
    51604 51605 51606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum187 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum187 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum187 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum188 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum188 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum188 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum189 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum189 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum189 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142259) =
      [(51604, 2), (51605, 2), (51606, 2)])

/-- Fully split scalar CSR row 142260, above 635347. -/
theorem row_142260 : ordinaryPi (FullData.A.row (142260 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635347) := ⟨Elkies28.K28Z004.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142260 : Fin 149155) 635347
    Elkies28.K28Z004.datum192.translatedRoot Elkies28.K28Z004.datum193.translatedRoot Elkies28.K28Z004.datum194.translatedRoot
    Elkies28.K28Z004.datum192.exponent Elkies28.K28Z004.datum193.exponent Elkies28.K28Z004.datum194.exponent
    Elkies28.K28Z004.datum192.root Elkies28.K28Z004.datum193.root Elkies28.K28Z004.datum194.root
    51609 51610 51611
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum192 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum192 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum192 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum193 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum193 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum193 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum194 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum194 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum194 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51611, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142260) =
      [(51609, 2), (51610, 2), (51611, 2)])

/-- Fully split scalar CSR row 142261, above 635363. -/
theorem row_142261 : ordinaryPi (FullData.A.row (142261 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635363) := ⟨Elkies28.K28Z004.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142261 : Fin 149155) 635363
    Elkies28.K28Z004.datum198.translatedRoot Elkies28.K28Z004.datum199.translatedRoot Elkies28.K28Z004.datum200.translatedRoot
    Elkies28.K28Z004.datum198.exponent Elkies28.K28Z004.datum199.exponent Elkies28.K28Z004.datum200.exponent
    Elkies28.K28Z004.datum198.root Elkies28.K28Z004.datum199.root Elkies28.K28Z004.datum200.root
    51615 51616 51617
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum198 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum198 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum198 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum199 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum199 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum199 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum200 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum200 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum200 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51617, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142261) =
      [(51615, 2), (51616, 2), (51617, 2)])

/-- Fully split scalar CSR row 142262, above 635389. -/
theorem row_142262 : ordinaryPi (FullData.A.row (142262 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635389) := ⟨Elkies28.K28Z004.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142262 : Fin 149155) 635389
    Elkies28.K28Z004.datum202.translatedRoot Elkies28.K28Z004.datum203.translatedRoot Elkies28.K28Z004.datum204.translatedRoot
    Elkies28.K28Z004.datum202.exponent Elkies28.K28Z004.datum203.exponent Elkies28.K28Z004.datum204.exponent
    Elkies28.K28Z004.datum202.root Elkies28.K28Z004.datum203.root Elkies28.K28Z004.datum204.root
    51619 51620 51621
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum202 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum202 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum202 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum203 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum203 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum203 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum204 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum204 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum204 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51621, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142262) =
      [(51619, 2), (51620, 2), (51621, 2)])

/-- Fully split scalar CSR row 142263, above 635441. -/
theorem row_142263 : ordinaryPi (FullData.A.row (142263 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635441) := ⟨Elkies28.K28Z004.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142263 : Fin 149155) 635441
    Elkies28.K28Z004.datum207.translatedRoot Elkies28.K28Z004.datum208.translatedRoot Elkies28.K28Z004.datum209.translatedRoot
    Elkies28.K28Z004.datum207.exponent Elkies28.K28Z004.datum208.exponent Elkies28.K28Z004.datum209.exponent
    Elkies28.K28Z004.datum207.root Elkies28.K28Z004.datum208.root Elkies28.K28Z004.datum209.root
    51624 51625 51626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum207 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum207 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum207 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum208 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum208 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum208 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum209 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum209 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum209 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142263) =
      [(51624, 2), (51625, 2), (51626, 2)])

/-- Fully split scalar CSR row 142264, above 635449. -/
theorem row_142264 : ordinaryPi (FullData.A.row (142264 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635449) := ⟨Elkies28.K28Z004.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142264 : Fin 149155) 635449
    Elkies28.K28Z004.datum210.translatedRoot Elkies28.K28Z004.datum211.translatedRoot Elkies28.K28Z004.datum212.translatedRoot
    Elkies28.K28Z004.datum210.exponent Elkies28.K28Z004.datum211.exponent Elkies28.K28Z004.datum212.exponent
    Elkies28.K28Z004.datum210.root Elkies28.K28Z004.datum211.root Elkies28.K28Z004.datum212.root
    51627 51628 51629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum210 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum210 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum210 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum211 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum211 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum211 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum212 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum212 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum212 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142264) =
      [(51627, 2), (51628, 2), (51629, 2)])

/-- Fully split scalar CSR row 142265, above 635483. -/
theorem row_142265 : ordinaryPi (FullData.A.row (142265 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635483) := ⟨Elkies28.K28Z004.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142265 : Fin 149155) 635483
    Elkies28.K28Z004.datum214.translatedRoot Elkies28.K28Z004.datum215.translatedRoot Elkies28.K28Z004.datum216.translatedRoot
    Elkies28.K28Z004.datum214.exponent Elkies28.K28Z004.datum215.exponent Elkies28.K28Z004.datum216.exponent
    Elkies28.K28Z004.datum214.root Elkies28.K28Z004.datum215.root Elkies28.K28Z004.datum216.root
    51631 51632 51633
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum214 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum214 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum214 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum215 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum215 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum215 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum216 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum216 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum216 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51633, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142265) =
      [(51631, 2), (51632, 2), (51633, 2)])

/-- Fully split scalar CSR row 142266, above 635507. -/
theorem row_142266 : ordinaryPi (FullData.A.row (142266 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635507) := ⟨Elkies28.K28Z004.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142266 : Fin 149155) 635507
    Elkies28.K28Z004.datum217.translatedRoot Elkies28.K28Z004.datum218.translatedRoot Elkies28.K28Z004.datum219.translatedRoot
    Elkies28.K28Z004.datum217.exponent Elkies28.K28Z004.datum218.exponent Elkies28.K28Z004.datum219.exponent
    Elkies28.K28Z004.datum217.root Elkies28.K28Z004.datum218.root Elkies28.K28Z004.datum219.root
    51634 51635 51636
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum217 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum217 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum217 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum218 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum218 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum218 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum219 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum219 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum219 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51636, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142266) =
      [(51634, 2), (51635, 2), (51636, 2)])

/-- Fully split scalar CSR row 142267, above 635567. -/
theorem row_142267 : ordinaryPi (FullData.A.row (142267 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635567) := ⟨Elkies28.K28Z004.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142267 : Fin 149155) 635567
    Elkies28.K28Z004.datum224.translatedRoot Elkies28.K28Z004.datum225.translatedRoot Elkies28.K28Z004.datum226.translatedRoot
    Elkies28.K28Z004.datum224.exponent Elkies28.K28Z004.datum225.exponent Elkies28.K28Z004.datum226.exponent
    Elkies28.K28Z004.datum224.root Elkies28.K28Z004.datum225.root Elkies28.K28Z004.datum226.root
    51641 51642 51643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum224 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum224 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum224 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum225 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum225 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum225 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum226 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum226 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum226 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142267) =
      [(51641, 2), (51642, 2), (51643, 2)])

/-- Fully split scalar CSR row 142268, above 635599. -/
theorem row_142268 : ordinaryPi (FullData.A.row (142268 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635599) := ⟨Elkies28.K28Z004.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142268 : Fin 149155) 635599
    Elkies28.K28Z004.datum227.translatedRoot Elkies28.K28Z004.datum228.translatedRoot Elkies28.K28Z004.datum229.translatedRoot
    Elkies28.K28Z004.datum227.exponent Elkies28.K28Z004.datum228.exponent Elkies28.K28Z004.datum229.exponent
    Elkies28.K28Z004.datum227.root Elkies28.K28Z004.datum228.root Elkies28.K28Z004.datum229.root
    51644 51645 51646
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum227 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum227 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum227 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum228 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum228 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum228 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum229 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum229 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum229 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51646, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142268) =
      [(51644, 2), (51645, 2), (51646, 2)])

/-- Fully split scalar CSR row 142269, above 635617. -/
theorem row_142269 : ordinaryPi (FullData.A.row (142269 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635617) := ⟨Elkies28.K28Z004.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142269 : Fin 149155) 635617
    Elkies28.K28Z004.datum231.translatedRoot Elkies28.K28Z004.datum232.translatedRoot Elkies28.K28Z004.datum233.translatedRoot
    Elkies28.K28Z004.datum231.exponent Elkies28.K28Z004.datum232.exponent Elkies28.K28Z004.datum233.exponent
    Elkies28.K28Z004.datum231.root Elkies28.K28Z004.datum232.root Elkies28.K28Z004.datum233.root
    51648 51649 51650
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum231 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum231 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum231 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum232 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum232 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum232 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum233 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum233 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum233 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51650, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142269) =
      [(51648, 2), (51649, 2), (51650, 2)])

/-- Fully split scalar CSR row 142270, above 635711. -/
theorem row_142270 : ordinaryPi (FullData.A.row (142270 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635711) := ⟨Elkies28.K28Z004.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142270 : Fin 149155) 635711
    Elkies28.K28Z004.datum239.translatedRoot Elkies28.K28Z004.datum240.translatedRoot Elkies28.K28Z004.datum241.translatedRoot
    Elkies28.K28Z004.datum239.exponent Elkies28.K28Z004.datum240.exponent Elkies28.K28Z004.datum241.exponent
    Elkies28.K28Z004.datum239.root Elkies28.K28Z004.datum240.root Elkies28.K28Z004.datum241.root
    51656 51657 51658
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum239 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum239 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum239 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum240 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum240 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum240 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum241 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum241 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum241 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51658, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142270) =
      [(51656, 2), (51657, 2), (51658, 2)])

/-- Fully split scalar CSR row 142271, above 635737. -/
theorem row_142271 : ordinaryPi (FullData.A.row (142271 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635737) := ⟨Elkies28.K28Z004.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142271 : Fin 149155) 635737
    Elkies28.K28Z004.datum244.translatedRoot Elkies28.K28Z004.datum245.translatedRoot Elkies28.K28Z004.datum246.translatedRoot
    Elkies28.K28Z004.datum244.exponent Elkies28.K28Z004.datum245.exponent Elkies28.K28Z004.datum246.exponent
    Elkies28.K28Z004.datum244.root Elkies28.K28Z004.datum245.root Elkies28.K28Z004.datum246.root
    51661 51662 51663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum244 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum244 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum244 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum245 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum245 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum245 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum246 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum246 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum246 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142271) =
      [(51661, 2), (51662, 2), (51663, 2)])

/-- Fully split scalar CSR row 142272, above 635837. -/
theorem row_142272 : ordinaryPi (FullData.A.row (142272 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635837) := ⟨Elkies28.K28Z004.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142272 : Fin 149155) 635837
    Elkies28.K28Z004.datum249.translatedRoot Elkies28.K28Z004.datum250.translatedRoot Elkies28.K28Z004.datum251.translatedRoot
    Elkies28.K28Z004.datum249.exponent Elkies28.K28Z004.datum250.exponent Elkies28.K28Z004.datum251.exponent
    Elkies28.K28Z004.datum249.root Elkies28.K28Z004.datum250.root Elkies28.K28Z004.datum251.root
    51666 51667 51668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum249 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum249 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum249 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum250 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum250 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum250 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum251 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum251 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum251 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142272) =
      [(51666, 2), (51667, 2), (51668, 2)])

/-- Fully split scalar CSR row 142273, above 635917. -/
theorem row_142273 : ordinaryPi (FullData.A.row (142273 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635917) := ⟨Elkies28.K28Z004.datum255.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142273 : Fin 149155) 635917
    Elkies28.K28Z004.datum255.translatedRoot Elkies28.K28Z004.datum256.translatedRoot Elkies28.K28Z004.datum257.translatedRoot
    Elkies28.K28Z004.datum255.exponent Elkies28.K28Z004.datum256.exponent Elkies28.K28Z004.datum257.exponent
    Elkies28.K28Z004.datum255.root Elkies28.K28Z004.datum256.root Elkies28.K28Z004.datum257.root
    51672 51673 51674
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum255 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum255 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum255 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum256 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum256 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum256 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum257 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum257 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum257 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51674, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142273) =
      [(51672, 2), (51673, 2), (51674, 2)])

/-- Fully split scalar CSR row 142274, above 635977. -/
theorem row_142274 : ordinaryPi (FullData.A.row (142274 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635977) := ⟨Elkies28.K28Z004.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142274 : Fin 149155) 635977
    Elkies28.K28Z004.datum261.translatedRoot Elkies28.K28Z004.datum262.translatedRoot Elkies28.K28Z004.datum263.translatedRoot
    Elkies28.K28Z004.datum261.exponent Elkies28.K28Z004.datum262.exponent Elkies28.K28Z004.datum263.exponent
    Elkies28.K28Z004.datum261.root Elkies28.K28Z004.datum262.root Elkies28.K28Z004.datum263.root
    51678 51679 51680
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum261 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum261 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum261 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum262 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum262 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum262 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum263 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum263 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum263 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51680, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142274) =
      [(51678, 2), (51679, 2), (51680, 2)])

/-- Fully split scalar CSR row 142275, above 635983. -/
theorem row_142275 : ordinaryPi (FullData.A.row (142275 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 635983) := ⟨Elkies28.K28Z004.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142275 : Fin 149155) 635983
    Elkies28.K28Z004.datum264.translatedRoot Elkies28.K28Z004.datum265.translatedRoot Elkies28.K28Z004.datum266.translatedRoot
    Elkies28.K28Z004.datum264.exponent Elkies28.K28Z004.datum265.exponent Elkies28.K28Z004.datum266.exponent
    Elkies28.K28Z004.datum264.root Elkies28.K28Z004.datum265.root Elkies28.K28Z004.datum266.root
    51681 51682 51683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum264 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum264 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum264 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum265 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum265 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum265 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum266 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum266 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum266 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142275) =
      [(51681, 2), (51682, 2), (51683, 2)])

/-- Fully split scalar CSR row 142276, above 636023. -/
theorem row_142276 : ordinaryPi (FullData.A.row (142276 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 636023) := ⟨Elkies28.K28Z004.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142276 : Fin 149155) 636023
    Elkies28.K28Z004.datum268.translatedRoot Elkies28.K28Z004.datum269.translatedRoot Elkies28.K28Z004.datum270.translatedRoot
    Elkies28.K28Z004.datum268.exponent Elkies28.K28Z004.datum269.exponent Elkies28.K28Z004.datum270.exponent
    Elkies28.K28Z004.datum268.root Elkies28.K28Z004.datum269.root Elkies28.K28Z004.datum270.root
    51685 51686 51687
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum268 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum268 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum268 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum269 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum269 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum269 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum270 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum270 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum270 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51687, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142276) =
      [(51685, 2), (51686, 2), (51687, 2)])

/-- Fully split scalar CSR row 142277, above 636137. -/
theorem row_142277 : ordinaryPi (FullData.A.row (142277 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 636137) := ⟨Elkies28.K28Z004.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142277 : Fin 149155) 636137
    Elkies28.K28Z004.datum277.translatedRoot Elkies28.K28Z004.datum278.translatedRoot Elkies28.K28Z004.datum279.translatedRoot
    Elkies28.K28Z004.datum277.exponent Elkies28.K28Z004.datum278.exponent Elkies28.K28Z004.datum279.exponent
    Elkies28.K28Z004.datum277.root Elkies28.K28Z004.datum278.root Elkies28.K28Z004.datum279.root
    51694 51695 51696
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum277 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum277 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum277 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum278 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum278 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum278 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum279 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum279 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum279 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51696, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142277) =
      [(51694, 2), (51695, 2), (51696, 2)])

/-- Fully split scalar CSR row 142278, above 636217. -/
theorem row_142278 : ordinaryPi (FullData.A.row (142278 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 636217) := ⟨Elkies28.K28Z004.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142278 : Fin 149155) 636217
    Elkies28.K28Z004.datum282.translatedRoot Elkies28.K28Z004.datum283.translatedRoot Elkies28.K28Z004.datum284.translatedRoot
    Elkies28.K28Z004.datum282.exponent Elkies28.K28Z004.datum283.exponent Elkies28.K28Z004.datum284.exponent
    Elkies28.K28Z004.datum282.root Elkies28.K28Z004.datum283.root Elkies28.K28Z004.datum284.root
    51699 51700 51701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum282 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum282 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum282 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum283 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum283 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum283 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum284 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum284 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum284 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142278) =
      [(51699, 2), (51700, 2), (51701, 2)])

/-- Fully split scalar CSR row 142279, above 636263. -/
theorem row_142279 : ordinaryPi (FullData.A.row (142279 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 636263) := ⟨Elkies28.K28Z004.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142279 : Fin 149155) 636263
    Elkies28.K28Z004.datum287.translatedRoot Elkies28.K28Z004.datum288.translatedRoot Elkies28.K28Z004.datum289.translatedRoot
    Elkies28.K28Z004.datum287.exponent Elkies28.K28Z004.datum288.exponent Elkies28.K28Z004.datum289.exponent
    Elkies28.K28Z004.datum287.root Elkies28.K28Z004.datum288.root Elkies28.K28Z004.datum289.root
    51704 51705 51706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum287 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum287 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum287 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum288 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum288 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum288 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum289 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum289 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum289 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142279) =
      [(51704, 2), (51705, 2), (51706, 2)])

/-- Fully split scalar CSR row 142280, above 636407. -/
theorem row_142280 : ordinaryPi (FullData.A.row (142280 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 636407) := ⟨Elkies28.K28Z004.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142280 : Fin 149155) 636407
    Elkies28.K28Z004.datum298.translatedRoot Elkies28.K28Z004.datum299.translatedRoot Elkies28.K28Z004.datum300.translatedRoot
    Elkies28.K28Z004.datum298.exponent Elkies28.K28Z004.datum299.exponent Elkies28.K28Z004.datum300.exponent
    Elkies28.K28Z004.datum298.root Elkies28.K28Z004.datum299.root Elkies28.K28Z004.datum300.root
    51715 51716 51717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum298 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum298 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum298 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum299 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum299 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum299 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum300 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum300 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum300 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142280) =
      [(51715, 2), (51716, 2), (51717, 2)])

/-- Fully split scalar CSR row 142281, above 636547. -/
theorem row_142281 : ordinaryPi (FullData.A.row (142281 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 636547) := ⟨Elkies28.K28Z004.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142281 : Fin 149155) 636547
    Elkies28.K28Z004.datum307.translatedRoot Elkies28.K28Z004.datum308.translatedRoot Elkies28.K28Z004.datum309.translatedRoot
    Elkies28.K28Z004.datum307.exponent Elkies28.K28Z004.datum308.exponent Elkies28.K28Z004.datum309.exponent
    Elkies28.K28Z004.datum307.root Elkies28.K28Z004.datum308.root Elkies28.K28Z004.datum309.root
    51724 51725 51726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum307 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum307 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum307 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum308 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum308 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum308 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum309 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum309 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum309 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142281) =
      [(51724, 2), (51725, 2), (51726, 2)])

/-- Fully split scalar CSR row 142282, above 636613. -/
theorem row_142282 : ordinaryPi (FullData.A.row (142282 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 636613) := ⟨Elkies28.K28Z004.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142282 : Fin 149155) 636613
    Elkies28.K28Z004.datum313.translatedRoot Elkies28.K28Z004.datum314.translatedRoot Elkies28.K28Z004.datum315.translatedRoot
    Elkies28.K28Z004.datum313.exponent Elkies28.K28Z004.datum314.exponent Elkies28.K28Z004.datum315.exponent
    Elkies28.K28Z004.datum313.root Elkies28.K28Z004.datum314.root Elkies28.K28Z004.datum315.root
    51730 51731 51732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum313 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum313 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum313 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum314 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum314 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum314 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum315 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum315 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum315 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142282) =
      [(51730, 2), (51731, 2), (51732, 2)])

/-- Fully split scalar CSR row 142283, above 636721. -/
theorem row_142283 : ordinaryPi (FullData.A.row (142283 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 636721) := ⟨Elkies28.K28Z004.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142283 : Fin 149155) 636721
    Elkies28.K28Z004.datum320.translatedRoot Elkies28.K28Z004.datum321.translatedRoot Elkies28.K28Z004.datum322.translatedRoot
    Elkies28.K28Z004.datum320.exponent Elkies28.K28Z004.datum321.exponent Elkies28.K28Z004.datum322.exponent
    Elkies28.K28Z004.datum320.root Elkies28.K28Z004.datum321.root Elkies28.K28Z004.datum322.root
    51737 51738 51739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum320 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum320 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum320 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum321 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum321 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum321 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum322 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum322 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum322 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142283) =
      [(51737, 2), (51738, 2), (51739, 2)])

/-- Fully split scalar CSR row 142284, above 636773. -/
theorem row_142284 : ordinaryPi (FullData.A.row (142284 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 636773) := ⟨Elkies28.K28Z004.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142284 : Fin 149155) 636773
    Elkies28.K28Z004.datum326.translatedRoot Elkies28.K28Z004.datum327.translatedRoot Elkies28.K28Z004.datum328.translatedRoot
    Elkies28.K28Z004.datum326.exponent Elkies28.K28Z004.datum327.exponent Elkies28.K28Z004.datum328.exponent
    Elkies28.K28Z004.datum326.root Elkies28.K28Z004.datum327.root Elkies28.K28Z004.datum328.root
    51743 51744 51745
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum326 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum326 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum326 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum327 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum327 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum327 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum328 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum328 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum328 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51745, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142284) =
      [(51743, 2), (51744, 2), (51745, 2)])

/-- Fully split scalar CSR row 142285, above 636997. -/
theorem row_142285 : ordinaryPi (FullData.A.row (142285 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 636997) := ⟨Elkies28.K28Z004.datum337.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142285 : Fin 149155) 636997
    Elkies28.K28Z004.datum337.translatedRoot Elkies28.K28Z004.datum338.translatedRoot Elkies28.K28Z004.datum339.translatedRoot
    Elkies28.K28Z004.datum337.exponent Elkies28.K28Z004.datum338.exponent Elkies28.K28Z004.datum339.exponent
    Elkies28.K28Z004.datum337.root Elkies28.K28Z004.datum338.root Elkies28.K28Z004.datum339.root
    51754 51755 51756
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum337 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum337 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum337 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum338 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum338 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum338 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum339 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum339 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum339 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51756, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142285) =
      [(51754, 2), (51755, 2), (51756, 2)])

/-- Fully split scalar CSR row 142286, above 637283. -/
theorem row_142286 : ordinaryPi (FullData.A.row (142286 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 637283) := ⟨Elkies28.K28Z004.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142286 : Fin 149155) 637283
    Elkies28.K28Z004.datum348.translatedRoot Elkies28.K28Z004.datum349.translatedRoot Elkies28.K28Z004.datum350.translatedRoot
    Elkies28.K28Z004.datum348.exponent Elkies28.K28Z004.datum349.exponent Elkies28.K28Z004.datum350.exponent
    Elkies28.K28Z004.datum348.root Elkies28.K28Z004.datum349.root Elkies28.K28Z004.datum350.root
    51765 51766 51767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum348 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum348 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum348 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum349 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum349 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum349 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum350 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum350 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum350 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142286) =
      [(51765, 2), (51766, 2), (51767, 2)])

/-- Fully split scalar CSR row 142287, above 637499. -/
theorem row_142287 : ordinaryPi (FullData.A.row (142287 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 637499) := ⟨Elkies28.K28Z004.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142287 : Fin 149155) 637499
    Elkies28.K28Z004.datum362.translatedRoot Elkies28.K28Z004.datum363.translatedRoot Elkies28.K28Z004.datum364.translatedRoot
    Elkies28.K28Z004.datum362.exponent Elkies28.K28Z004.datum363.exponent Elkies28.K28Z004.datum364.exponent
    Elkies28.K28Z004.datum362.root Elkies28.K28Z004.datum363.root Elkies28.K28Z004.datum364.root
    51779 51780 51781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum362 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum362 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum362 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum363 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum363 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum363 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum364 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum364 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum364 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142287) =
      [(51779, 2), (51780, 2), (51781, 2)])

/-- Fully split scalar CSR row 142288, above 637709. -/
theorem row_142288 : ordinaryPi (FullData.A.row (142288 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 637709) := ⟨Elkies28.K28Z004.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142288 : Fin 149155) 637709
    Elkies28.K28Z004.datum371.translatedRoot Elkies28.K28Z004.datum372.translatedRoot Elkies28.K28Z004.datum373.translatedRoot
    Elkies28.K28Z004.datum371.exponent Elkies28.K28Z004.datum372.exponent Elkies28.K28Z004.datum373.exponent
    Elkies28.K28Z004.datum371.root Elkies28.K28Z004.datum372.root Elkies28.K28Z004.datum373.root
    51788 51789 51790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum371 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum371 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum371 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum372 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum372 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum372 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum373 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum373 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum373 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142288) =
      [(51788, 2), (51789, 2), (51790, 2)])

/-- Fully split scalar CSR row 142289, above 637717. -/
theorem row_142289 : ordinaryPi (FullData.A.row (142289 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 637717) := ⟨Elkies28.K28Z004.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142289 : Fin 149155) 637717
    Elkies28.K28Z004.datum375.translatedRoot Elkies28.K28Z004.datum376.translatedRoot Elkies28.K28Z004.datum377.translatedRoot
    Elkies28.K28Z004.datum375.exponent Elkies28.K28Z004.datum376.exponent Elkies28.K28Z004.datum377.exponent
    Elkies28.K28Z004.datum375.root Elkies28.K28Z004.datum376.root Elkies28.K28Z004.datum377.root
    51792 51793 51794
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum375 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum375 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum375 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum376 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum376 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum376 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum377 ∈ Elkies28.K28C258.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum377 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum377 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51794, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142289) =
      [(51792, 2), (51793, 2), (51794, 2)])

/-- Fully split scalar CSR row 142290, above 637781. -/
theorem row_142290 : ordinaryPi (FullData.A.row (142290 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 637781) := ⟨Elkies28.K28Z004.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142290 : Fin 149155) 637781
    Elkies28.K28Z004.datum383.translatedRoot Elkies28.K28Z004.datum384.translatedRoot Elkies28.K28Z004.datum385.translatedRoot
    Elkies28.K28Z004.datum383.exponent Elkies28.K28Z004.datum384.exponent Elkies28.K28Z004.datum385.exponent
    Elkies28.K28Z004.datum383.root Elkies28.K28Z004.datum384.root Elkies28.K28Z004.datum385.root
    51800 51801 51802
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum383 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum383 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum383 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum384 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum384 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum384 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum385 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum385 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum385 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51802, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142290) =
      [(51800, 2), (51801, 2), (51802, 2)])

/-- Fully split scalar CSR row 142291, above 637787. -/
theorem row_142291 : ordinaryPi (FullData.A.row (142291 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 637787) := ⟨Elkies28.K28Z004.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142291 : Fin 149155) 637787
    Elkies28.K28Z004.datum386.translatedRoot Elkies28.K28Z004.datum387.translatedRoot Elkies28.K28Z004.datum388.translatedRoot
    Elkies28.K28Z004.datum386.exponent Elkies28.K28Z004.datum387.exponent Elkies28.K28Z004.datum388.exponent
    Elkies28.K28Z004.datum386.root Elkies28.K28Z004.datum387.root Elkies28.K28Z004.datum388.root
    51803 51804 51805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum386 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum386 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum386 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum387 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum387 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum387 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum388 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum388 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum388 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142291) =
      [(51803, 2), (51804, 2), (51805, 2)])

/-- Fully split scalar CSR row 142292, above 637817. -/
theorem row_142292 : ordinaryPi (FullData.A.row (142292 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 637817) := ⟨Elkies28.K28Z004.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142292 : Fin 149155) 637817
    Elkies28.K28Z004.datum389.translatedRoot Elkies28.K28Z004.datum390.translatedRoot Elkies28.K28Z004.datum391.translatedRoot
    Elkies28.K28Z004.datum389.exponent Elkies28.K28Z004.datum390.exponent Elkies28.K28Z004.datum391.exponent
    Elkies28.K28Z004.datum389.root Elkies28.K28Z004.datum390.root Elkies28.K28Z004.datum391.root
    51806 51807 51808
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum389 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum389 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum389 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum390 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum390 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum390 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum391 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum391 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum391 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51808, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142292) =
      [(51806, 2), (51807, 2), (51808, 2)])

/-- Fully split scalar CSR row 142293, above 637873. -/
theorem row_142293 : ordinaryPi (FullData.A.row (142293 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 637873) := ⟨Elkies28.K28Z004.datum393.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142293 : Fin 149155) 637873
    Elkies28.K28Z004.datum393.translatedRoot Elkies28.K28Z004.datum394.translatedRoot Elkies28.K28Z004.datum395.translatedRoot
    Elkies28.K28Z004.datum393.exponent Elkies28.K28Z004.datum394.exponent Elkies28.K28Z004.datum395.exponent
    Elkies28.K28Z004.datum393.root Elkies28.K28Z004.datum394.root Elkies28.K28Z004.datum395.root
    51810 51811 51812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum393 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum393 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum393 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum394 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum394 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum394 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum395 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum395 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum395 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142293) =
      [(51810, 2), (51811, 2), (51812, 2)])

/-- Fully split scalar CSR row 142294, above 638047. -/
theorem row_142294 : ordinaryPi (FullData.A.row (142294 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 638047) := ⟨Elkies28.K28Z004.datum401.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142294 : Fin 149155) 638047
    Elkies28.K28Z004.datum401.translatedRoot Elkies28.K28Z004.datum402.translatedRoot Elkies28.K28Z004.datum403.translatedRoot
    Elkies28.K28Z004.datum401.exponent Elkies28.K28Z004.datum402.exponent Elkies28.K28Z004.datum403.exponent
    Elkies28.K28Z004.datum401.root Elkies28.K28Z004.datum402.root Elkies28.K28Z004.datum403.root
    51818 51819 51820
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum401 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum401 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum401 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum402 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum402 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum402 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum403 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum403 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum403 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51820, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142294) =
      [(51818, 2), (51819, 2), (51820, 2)])

/-- Fully split scalar CSR row 142295, above 638063. -/
theorem row_142295 : ordinaryPi (FullData.A.row (142295 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 638063) := ⟨Elkies28.K28Z004.datum406.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142295 : Fin 149155) 638063
    Elkies28.K28Z004.datum406.translatedRoot Elkies28.K28Z004.datum407.translatedRoot Elkies28.K28Z004.datum408.translatedRoot
    Elkies28.K28Z004.datum406.exponent Elkies28.K28Z004.datum407.exponent Elkies28.K28Z004.datum408.exponent
    Elkies28.K28Z004.datum406.root Elkies28.K28Z004.datum407.root Elkies28.K28Z004.datum408.root
    51823 51824 51825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum406 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum406 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum406 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum407 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum407 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum407 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum408 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum408 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum408 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142295) =
      [(51823, 2), (51824, 2), (51825, 2)])

/-- Fully split scalar CSR row 142296, above 638081. -/
theorem row_142296 : ordinaryPi (FullData.A.row (142296 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 638081) := ⟨Elkies28.K28Z004.datum409.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142296 : Fin 149155) 638081
    Elkies28.K28Z004.datum409.translatedRoot Elkies28.K28Z004.datum410.translatedRoot Elkies28.K28Z004.datum411.translatedRoot
    Elkies28.K28Z004.datum409.exponent Elkies28.K28Z004.datum410.exponent Elkies28.K28Z004.datum411.exponent
    Elkies28.K28Z004.datum409.root Elkies28.K28Z004.datum410.root Elkies28.K28Z004.datum411.root
    51826 51827 51828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum409 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum409 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum409 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum410 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum410 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum410 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum411 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum411 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum411 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142296) =
      [(51826, 2), (51827, 2), (51828, 2)])

/-- Fully split scalar CSR row 142297, above 638179. -/
theorem row_142297 : ordinaryPi (FullData.A.row (142297 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 638179) := ⟨Elkies28.K28Z004.datum416.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142297 : Fin 149155) 638179
    Elkies28.K28Z004.datum416.translatedRoot Elkies28.K28Z004.datum417.translatedRoot Elkies28.K28Z004.datum418.translatedRoot
    Elkies28.K28Z004.datum416.exponent Elkies28.K28Z004.datum417.exponent Elkies28.K28Z004.datum418.exponent
    Elkies28.K28Z004.datum416.root Elkies28.K28Z004.datum417.root Elkies28.K28Z004.datum418.root
    51833 51834 51835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum416 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum416 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum416 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum417 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum417 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum417 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum418 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum418 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum418 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142297) =
      [(51833, 2), (51834, 2), (51835, 2)])

/-- Fully split scalar CSR row 142298, above 638233. -/
theorem row_142298 : ordinaryPi (FullData.A.row (142298 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 638233) := ⟨Elkies28.K28Z004.datum420.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142298 : Fin 149155) 638233
    Elkies28.K28Z004.datum420.translatedRoot Elkies28.K28Z004.datum421.translatedRoot Elkies28.K28Z004.datum422.translatedRoot
    Elkies28.K28Z004.datum420.exponent Elkies28.K28Z004.datum421.exponent Elkies28.K28Z004.datum422.exponent
    Elkies28.K28Z004.datum420.root Elkies28.K28Z004.datum421.root Elkies28.K28Z004.datum422.root
    51837 51838 51839
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum420 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum420 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum420 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum421 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum421 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum421 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum422 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum422 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum422 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51839, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142298) =
      [(51837, 2), (51838, 2), (51839, 2)])

/-- Fully split scalar CSR row 142299, above 638431. -/
theorem row_142299 : ordinaryPi (FullData.A.row (142299 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 638431) := ⟨Elkies28.K28Z004.datum430.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142299 : Fin 149155) 638431
    Elkies28.K28Z004.datum430.translatedRoot Elkies28.K28Z004.datum431.translatedRoot Elkies28.K28Z004.datum432.translatedRoot
    Elkies28.K28Z004.datum430.exponent Elkies28.K28Z004.datum431.exponent Elkies28.K28Z004.datum432.exponent
    Elkies28.K28Z004.datum430.root Elkies28.K28Z004.datum431.root Elkies28.K28Z004.datum432.root
    51847 51848 51849
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum430 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum430 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum430 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum431 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum431 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum431 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum432 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum432 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum432 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51849, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142299) =
      [(51847, 2), (51848, 2), (51849, 2)])

/-- Fully split scalar CSR row 142300, above 638453. -/
theorem row_142300 : ordinaryPi (FullData.A.row (142300 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 638453) := ⟨Elkies28.K28Z004.datum434.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142300 : Fin 149155) 638453
    Elkies28.K28Z004.datum434.translatedRoot Elkies28.K28Z004.datum435.translatedRoot Elkies28.K28Z004.datum436.translatedRoot
    Elkies28.K28Z004.datum434.exponent Elkies28.K28Z004.datum435.exponent Elkies28.K28Z004.datum436.exponent
    Elkies28.K28Z004.datum434.root Elkies28.K28Z004.datum435.root Elkies28.K28Z004.datum436.root
    51851 51852 51853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum434 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum434 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum434 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum435 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum435 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum435 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum436 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum436 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum436 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142300) =
      [(51851, 2), (51852, 2), (51853, 2)])

/-- Fully split scalar CSR row 142301, above 638567. -/
theorem row_142301 : ordinaryPi (FullData.A.row (142301 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 638567) := ⟨Elkies28.K28Z004.datum440.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142301 : Fin 149155) 638567
    Elkies28.K28Z004.datum440.translatedRoot Elkies28.K28Z004.datum441.translatedRoot Elkies28.K28Z004.datum442.translatedRoot
    Elkies28.K28Z004.datum440.exponent Elkies28.K28Z004.datum441.exponent Elkies28.K28Z004.datum442.exponent
    Elkies28.K28Z004.datum440.root Elkies28.K28Z004.datum441.root Elkies28.K28Z004.datum442.root
    51857 51858 51859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum440 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum440 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum440 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum441 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum441 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum441 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum442 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum442 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum442 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142301) =
      [(51857, 2), (51858, 2), (51859, 2)])

/-- Fully split scalar CSR row 142302, above 638587. -/
theorem row_142302 : ordinaryPi (FullData.A.row (142302 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 638587) := ⟨Elkies28.K28Z004.datum444.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142302 : Fin 149155) 638587
    Elkies28.K28Z004.datum444.translatedRoot Elkies28.K28Z004.datum445.translatedRoot Elkies28.K28Z004.datum446.translatedRoot
    Elkies28.K28Z004.datum444.exponent Elkies28.K28Z004.datum445.exponent Elkies28.K28Z004.datum446.exponent
    Elkies28.K28Z004.datum444.root Elkies28.K28Z004.datum445.root Elkies28.K28Z004.datum446.root
    51861 51862 51863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum444 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum444 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum444 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum445 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum445 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum445 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum446 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum446 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum446 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142302) =
      [(51861, 2), (51862, 2), (51863, 2)])

/-- Fully split scalar CSR row 142303, above 638857. -/
theorem row_142303 : ordinaryPi (FullData.A.row (142303 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 638857) := ⟨Elkies28.K28Z004.datum452.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142303 : Fin 149155) 638857
    Elkies28.K28Z004.datum452.translatedRoot Elkies28.K28Z004.datum453.translatedRoot Elkies28.K28Z004.datum454.translatedRoot
    Elkies28.K28Z004.datum452.exponent Elkies28.K28Z004.datum453.exponent Elkies28.K28Z004.datum454.exponent
    Elkies28.K28Z004.datum452.root Elkies28.K28Z004.datum453.root Elkies28.K28Z004.datum454.root
    51869 51870 51871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum452 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum452 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum452 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum453 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum453 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum453 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum454 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum454 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum454 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142303) =
      [(51869, 2), (51870, 2), (51871, 2)])

/-- Fully split scalar CSR row 142304, above 638861. -/
theorem row_142304 : ordinaryPi (FullData.A.row (142304 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 638861) := ⟨Elkies28.K28Z004.datum455.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142304 : Fin 149155) 638861
    Elkies28.K28Z004.datum455.translatedRoot Elkies28.K28Z004.datum456.translatedRoot Elkies28.K28Z004.datum457.translatedRoot
    Elkies28.K28Z004.datum455.exponent Elkies28.K28Z004.datum456.exponent Elkies28.K28Z004.datum457.exponent
    Elkies28.K28Z004.datum455.root Elkies28.K28Z004.datum456.root Elkies28.K28Z004.datum457.root
    51872 51873 51874
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum455 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum455 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum455 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum456 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum456 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum456 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum457 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum457 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum457 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51874, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142304) =
      [(51872, 2), (51873, 2), (51874, 2)])

/-- Fully split scalar CSR row 142305, above 639043. -/
theorem row_142305 : ordinaryPi (FullData.A.row (142305 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 639043) := ⟨Elkies28.K28Z004.datum466.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142305 : Fin 149155) 639043
    Elkies28.K28Z004.datum466.translatedRoot Elkies28.K28Z004.datum467.translatedRoot Elkies28.K28Z004.datum468.translatedRoot
    Elkies28.K28Z004.datum466.exponent Elkies28.K28Z004.datum467.exponent Elkies28.K28Z004.datum468.exponent
    Elkies28.K28Z004.datum466.root Elkies28.K28Z004.datum467.root Elkies28.K28Z004.datum468.root
    51883 51884 51885
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum466 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum466 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum466 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum466 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum466 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum467 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum467 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum467 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum468 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum468 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum468 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51885, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142305) =
      [(51883, 2), (51884, 2), (51885, 2)])

/-- Fully split scalar CSR row 142306, above 639167. -/
theorem row_142306 : ordinaryPi (FullData.A.row (142306 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 639167) := ⟨Elkies28.K28Z004.datum472.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142306 : Fin 149155) 639167
    Elkies28.K28Z004.datum472.translatedRoot Elkies28.K28Z004.datum473.translatedRoot Elkies28.K28Z004.datum474.translatedRoot
    Elkies28.K28Z004.datum472.exponent Elkies28.K28Z004.datum473.exponent Elkies28.K28Z004.datum474.exponent
    Elkies28.K28Z004.datum472.root Elkies28.K28Z004.datum473.root Elkies28.K28Z004.datum474.root
    51889 51890 51891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum472 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum472 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum472 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum473 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum473 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum473 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum474 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum474 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum474 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142306) =
      [(51889, 2), (51890, 2), (51891, 2)])

/-- Fully split scalar CSR row 142307, above 639299. -/
theorem row_142307 : ordinaryPi (FullData.A.row (142307 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 639299) := ⟨Elkies28.K28Z004.datum478.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142307 : Fin 149155) 639299
    Elkies28.K28Z004.datum478.translatedRoot Elkies28.K28Z004.datum479.translatedRoot Elkies28.K28Z004.datum480.translatedRoot
    Elkies28.K28Z004.datum478.exponent Elkies28.K28Z004.datum479.exponent Elkies28.K28Z004.datum480.exponent
    Elkies28.K28Z004.datum478.root Elkies28.K28Z004.datum479.root Elkies28.K28Z004.datum480.root
    51895 51896 51897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum478 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum478 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum478 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum479 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum479 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum479 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum480 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum480 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum480 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142307) =
      [(51895, 2), (51896, 2), (51897, 2)])

/-- Fully split scalar CSR row 142308, above 639371. -/
theorem row_142308 : ordinaryPi (FullData.A.row (142308 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 639371) := ⟨Elkies28.K28Z004.datum484.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142308 : Fin 149155) 639371
    Elkies28.K28Z004.datum484.translatedRoot Elkies28.K28Z004.datum485.translatedRoot Elkies28.K28Z004.datum486.translatedRoot
    Elkies28.K28Z004.datum484.exponent Elkies28.K28Z004.datum485.exponent Elkies28.K28Z004.datum486.exponent
    Elkies28.K28Z004.datum484.root Elkies28.K28Z004.datum485.root Elkies28.K28Z004.datum486.root
    51901 51902 51903
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum484 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum484 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum484 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum485 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum485 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum485 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum486 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum486 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum486 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51903, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142308) =
      [(51901, 2), (51902, 2), (51903, 2)])

/-- Fully split scalar CSR row 142309, above 639491. -/
theorem row_142309 : ordinaryPi (FullData.A.row (142309 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 639491) := ⟨Elkies28.K28Z004.datum489.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142309 : Fin 149155) 639491
    Elkies28.K28Z004.datum489.translatedRoot Elkies28.K28Z004.datum490.translatedRoot Elkies28.K28Z004.datum491.translatedRoot
    Elkies28.K28Z004.datum489.exponent Elkies28.K28Z004.datum490.exponent Elkies28.K28Z004.datum491.exponent
    Elkies28.K28Z004.datum489.root Elkies28.K28Z004.datum490.root Elkies28.K28Z004.datum491.root
    51906 51907 51908
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum489 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum489 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum489 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum490 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum490 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum490 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum491 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum491 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum491 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51908, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142309) =
      [(51906, 2), (51907, 2), (51908, 2)])

/-- Fully split scalar CSR row 142310, above 639547. -/
theorem row_142310 : ordinaryPi (FullData.A.row (142310 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 639547) := ⟨Elkies28.K28Z004.datum494.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142310 : Fin 149155) 639547
    Elkies28.K28Z004.datum494.translatedRoot Elkies28.K28Z004.datum495.translatedRoot Elkies28.K28Z004.datum496.translatedRoot
    Elkies28.K28Z004.datum494.exponent Elkies28.K28Z004.datum495.exponent Elkies28.K28Z004.datum496.exponent
    Elkies28.K28Z004.datum494.root Elkies28.K28Z004.datum495.root Elkies28.K28Z004.datum496.root
    51911 51912 51913
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum494 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum494 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum494 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum495 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum495 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum495 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum496 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum496 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum496 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51913, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142310) =
      [(51911, 2), (51912, 2), (51913, 2)])

/-- Fully split scalar CSR row 142311, above 639671. -/
theorem row_142311 : ordinaryPi (FullData.A.row (142311 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 639671) := ⟨Elkies28.K28Z004.datum501.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142311 : Fin 149155) 639671
    Elkies28.K28Z004.datum501.translatedRoot Elkies28.K28Z004.datum502.translatedRoot Elkies28.K28Z004.datum503.translatedRoot
    Elkies28.K28Z004.datum501.exponent Elkies28.K28Z004.datum502.exponent Elkies28.K28Z004.datum503.exponent
    Elkies28.K28Z004.datum501.root Elkies28.K28Z004.datum502.root Elkies28.K28Z004.datum503.root
    51918 51919 51920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum501 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum501 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum501 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum502 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum502 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum502 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum503 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum503 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum503 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142311) =
      [(51918, 2), (51919, 2), (51920, 2)])

/-- Fully split scalar CSR row 142312, above 639703. -/
theorem row_142312 : ordinaryPi (FullData.A.row (142312 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 639703) := ⟨Elkies28.K28Z004.datum506.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142312 : Fin 149155) 639703
    Elkies28.K28Z004.datum506.translatedRoot Elkies28.K28Z004.datum507.translatedRoot Elkies28.K28Z004.datum508.translatedRoot
    Elkies28.K28Z004.datum506.exponent Elkies28.K28Z004.datum507.exponent Elkies28.K28Z004.datum508.exponent
    Elkies28.K28Z004.datum506.root Elkies28.K28Z004.datum507.root Elkies28.K28Z004.datum508.root
    51923 51924 51925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum506 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum506 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum506 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum507 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum507 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum507 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum508 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum508 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum508 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142312) =
      [(51923, 2), (51924, 2), (51925, 2)])

/-- Fully split scalar CSR row 142313, above 639757. -/
theorem row_142313 : ordinaryPi (FullData.A.row (142313 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 639757) := ⟨Elkies28.K28Z004.datum512.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142313 : Fin 149155) 639757
    Elkies28.K28Z004.datum512.translatedRoot Elkies28.K28Z004.datum513.translatedRoot Elkies28.K28Z004.datum514.translatedRoot
    Elkies28.K28Z004.datum512.exponent Elkies28.K28Z004.datum513.exponent Elkies28.K28Z004.datum514.exponent
    Elkies28.K28Z004.datum512.root Elkies28.K28Z004.datum513.root Elkies28.K28Z004.datum514.root
    51929 51930 51931
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum512 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum512 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum512 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum513 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum513 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum513 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum514 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum514 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum514 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51931, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142313) =
      [(51929, 2), (51930, 2), (51931, 2)])

/-- Fully split scalar CSR row 142314, above 639839. -/
theorem row_142314 : ordinaryPi (FullData.A.row (142314 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 639839) := ⟨Elkies28.K28Z004.datum515.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142314 : Fin 149155) 639839
    Elkies28.K28Z004.datum515.translatedRoot Elkies28.K28Z004.datum516.translatedRoot Elkies28.K28Z004.datum517.translatedRoot
    Elkies28.K28Z004.datum515.exponent Elkies28.K28Z004.datum516.exponent Elkies28.K28Z004.datum517.exponent
    Elkies28.K28Z004.datum515.root Elkies28.K28Z004.datum516.root Elkies28.K28Z004.datum517.root
    51932 51933 51934
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum515 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum515 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum515 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum516 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum516 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum516 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum517 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum517 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum517 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51934, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142314) =
      [(51932, 2), (51933, 2), (51934, 2)])

/-- Fully split scalar CSR row 142315, above 639857. -/
theorem row_142315 : ordinaryPi (FullData.A.row (142315 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 639857) := ⟨Elkies28.K28Z004.datum519.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142315 : Fin 149155) 639857
    Elkies28.K28Z004.datum519.translatedRoot Elkies28.K28Z004.datum520.translatedRoot Elkies28.K28Z004.datum521.translatedRoot
    Elkies28.K28Z004.datum519.exponent Elkies28.K28Z004.datum520.exponent Elkies28.K28Z004.datum521.exponent
    Elkies28.K28Z004.datum519.root Elkies28.K28Z004.datum520.root Elkies28.K28Z004.datum521.root
    51936 51937 51938
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum519 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum519 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum519 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum520 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum520 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum520 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum521 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum521 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum521 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51938, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142315) =
      [(51936, 2), (51937, 2), (51938, 2)])

/-- Fully split scalar CSR row 142316, above 639907. -/
theorem row_142316 : ordinaryPi (FullData.A.row (142316 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 639907) := ⟨Elkies28.K28Z004.datum522.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142316 : Fin 149155) 639907
    Elkies28.K28Z004.datum522.translatedRoot Elkies28.K28Z004.datum523.translatedRoot Elkies28.K28Z004.datum524.translatedRoot
    Elkies28.K28Z004.datum522.exponent Elkies28.K28Z004.datum523.exponent Elkies28.K28Z004.datum524.exponent
    Elkies28.K28Z004.datum522.root Elkies28.K28Z004.datum523.root Elkies28.K28Z004.datum524.root
    51939 51940 51941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum522 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum522 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum522 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum523 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum523 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum523 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum524 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum524 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum524 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142316) =
      [(51939, 2), (51940, 2), (51941, 2)])

/-- Fully split scalar CSR row 142317, above 640121. -/
theorem row_142317 : ordinaryPi (FullData.A.row (142317 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 640121) := ⟨Elkies28.K28Z004.datum534.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142317 : Fin 149155) 640121
    Elkies28.K28Z004.datum534.translatedRoot Elkies28.K28Z004.datum535.translatedRoot Elkies28.K28Z004.datum536.translatedRoot
    Elkies28.K28Z004.datum534.exponent Elkies28.K28Z004.datum535.exponent Elkies28.K28Z004.datum536.exponent
    Elkies28.K28Z004.datum534.root Elkies28.K28Z004.datum535.root Elkies28.K28Z004.datum536.root
    51951 51952 51953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum534 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum534 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum534 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum535 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum535 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum535 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum536 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum536 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum536 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142317) =
      [(51951, 2), (51952, 2), (51953, 2)])

/-- Fully split scalar CSR row 142318, above 640151. -/
theorem row_142318 : ordinaryPi (FullData.A.row (142318 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 640151) := ⟨Elkies28.K28Z004.datum539.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142318 : Fin 149155) 640151
    Elkies28.K28Z004.datum539.translatedRoot Elkies28.K28Z004.datum540.translatedRoot Elkies28.K28Z004.datum541.translatedRoot
    Elkies28.K28Z004.datum539.exponent Elkies28.K28Z004.datum540.exponent Elkies28.K28Z004.datum541.exponent
    Elkies28.K28Z004.datum539.root Elkies28.K28Z004.datum540.root Elkies28.K28Z004.datum541.root
    51956 51957 51958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum539 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum539 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum539 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum540 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum540 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum540 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum540 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum540 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum541 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum541 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum541 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142318) =
      [(51956, 2), (51957, 2), (51958, 2)])

/-- Fully split scalar CSR row 142319, above 640219. -/
theorem row_142319 : ordinaryPi (FullData.A.row (142319 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 640219) := ⟨Elkies28.K28Z004.datum543.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142319 : Fin 149155) 640219
    Elkies28.K28Z004.datum543.translatedRoot Elkies28.K28Z004.datum544.translatedRoot Elkies28.K28Z004.datum545.translatedRoot
    Elkies28.K28Z004.datum543.exponent Elkies28.K28Z004.datum544.exponent Elkies28.K28Z004.datum545.exponent
    Elkies28.K28Z004.datum543.root Elkies28.K28Z004.datum544.root Elkies28.K28Z004.datum545.root
    51960 51961 51962
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum543 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum543 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum543 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum544 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum544 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum544 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum545 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum545 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum545 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51962, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142319) =
      [(51960, 2), (51961, 2), (51962, 2)])

/-- Fully split scalar CSR row 142320, above 640223. -/
theorem row_142320 : ordinaryPi (FullData.A.row (142320 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 640223) := ⟨Elkies28.K28Z004.datum546.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142320 : Fin 149155) 640223
    Elkies28.K28Z004.datum546.translatedRoot Elkies28.K28Z004.datum547.translatedRoot Elkies28.K28Z004.datum548.translatedRoot
    Elkies28.K28Z004.datum546.exponent Elkies28.K28Z004.datum547.exponent Elkies28.K28Z004.datum548.exponent
    Elkies28.K28Z004.datum546.root Elkies28.K28Z004.datum547.root Elkies28.K28Z004.datum548.root
    51963 51964 51965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum546 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum546 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum546 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum547 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum547 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum547 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum548 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum548 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum548 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142320) =
      [(51963, 2), (51964, 2), (51965, 2)])

/-- Fully split scalar CSR row 142321, above 640247. -/
theorem row_142321 : ordinaryPi (FullData.A.row (142321 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 640247) := ⟨Elkies28.K28Z004.datum550.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142321 : Fin 149155) 640247
    Elkies28.K28Z004.datum550.translatedRoot Elkies28.K28Z004.datum551.translatedRoot Elkies28.K28Z004.datum552.translatedRoot
    Elkies28.K28Z004.datum550.exponent Elkies28.K28Z004.datum551.exponent Elkies28.K28Z004.datum552.exponent
    Elkies28.K28Z004.datum550.root Elkies28.K28Z004.datum551.root Elkies28.K28Z004.datum552.root
    51967 51968 51969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum550 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum550 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum550 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum551 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum551 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum551 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum552 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum552 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum552 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142321) =
      [(51967, 2), (51968, 2), (51969, 2)])

/-- Fully split scalar CSR row 142322, above 640363. -/
theorem row_142322 : ordinaryPi (FullData.A.row (142322 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 640363) := ⟨Elkies28.K28Z004.datum557.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142322 : Fin 149155) 640363
    Elkies28.K28Z004.datum557.translatedRoot Elkies28.K28Z004.datum558.translatedRoot Elkies28.K28Z004.datum559.translatedRoot
    Elkies28.K28Z004.datum557.exponent Elkies28.K28Z004.datum558.exponent Elkies28.K28Z004.datum559.exponent
    Elkies28.K28Z004.datum557.root Elkies28.K28Z004.datum558.root Elkies28.K28Z004.datum559.root
    51974 51975 51976
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum557 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum557 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum557 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum558 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum558 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum558 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum559 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum559 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum559 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51976, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142322) =
      [(51974, 2), (51975, 2), (51976, 2)])

/-- Fully split scalar CSR row 142323, above 640411. -/
theorem row_142323 : ordinaryPi (FullData.A.row (142323 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 640411) := ⟨Elkies28.K28Z004.datum561.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142323 : Fin 149155) 640411
    Elkies28.K28Z004.datum561.translatedRoot Elkies28.K28Z004.datum562.translatedRoot Elkies28.K28Z004.datum563.translatedRoot
    Elkies28.K28Z004.datum561.exponent Elkies28.K28Z004.datum562.exponent Elkies28.K28Z004.datum563.exponent
    Elkies28.K28Z004.datum561.root Elkies28.K28Z004.datum562.root Elkies28.K28Z004.datum563.root
    51978 51979 51980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum561 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum561 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum561 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum562 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum562 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum562 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum563 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum563 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum563 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142323) =
      [(51978, 2), (51979, 2), (51980, 2)])

/-- Fully split scalar CSR row 142324, above 640457. -/
theorem row_142324 : ordinaryPi (FullData.A.row (142324 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 640457) := ⟨Elkies28.K28Z004.datum565.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142324 : Fin 149155) 640457
    Elkies28.K28Z004.datum565.translatedRoot Elkies28.K28Z004.datum566.translatedRoot Elkies28.K28Z004.datum567.translatedRoot
    Elkies28.K28Z004.datum565.exponent Elkies28.K28Z004.datum566.exponent Elkies28.K28Z004.datum567.exponent
    Elkies28.K28Z004.datum565.root Elkies28.K28Z004.datum566.root Elkies28.K28Z004.datum567.root
    51982 51983 51984
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum565 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum565 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum565 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum566 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum566 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum566 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum567 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum567 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum567 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51984, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142324) =
      [(51982, 2), (51983, 2), (51984, 2)])

/-- Fully split scalar CSR row 142325, above 640483. -/
theorem row_142325 : ordinaryPi (FullData.A.row (142325 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 640483) := ⟨Elkies28.K28Z004.datum570.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142325 : Fin 149155) 640483
    Elkies28.K28Z004.datum570.translatedRoot Elkies28.K28Z004.datum571.translatedRoot Elkies28.K28Z004.datum572.translatedRoot
    Elkies28.K28Z004.datum570.exponent Elkies28.K28Z004.datum571.exponent Elkies28.K28Z004.datum572.exponent
    Elkies28.K28Z004.datum570.root Elkies28.K28Z004.datum571.root Elkies28.K28Z004.datum572.root
    51987 51988 51989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum570 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum570 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum570 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum571 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum571 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum571 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum572 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum572 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum572 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142325) =
      [(51987, 2), (51988, 2), (51989, 2)])

/-- Fully split scalar CSR row 142326, above 640579. -/
theorem row_142326 : ordinaryPi (FullData.A.row (142326 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 640579) := ⟨Elkies28.K28Z004.datum575.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142326 : Fin 149155) 640579
    Elkies28.K28Z004.datum575.translatedRoot Elkies28.K28Z004.datum576.translatedRoot Elkies28.K28Z004.datum577.translatedRoot
    Elkies28.K28Z004.datum575.exponent Elkies28.K28Z004.datum576.exponent Elkies28.K28Z004.datum577.exponent
    Elkies28.K28Z004.datum575.root Elkies28.K28Z004.datum576.root Elkies28.K28Z004.datum577.root
    51992 51993 51994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum575 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum575 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum575 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum576 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum576 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum576 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum577 ∈ Elkies28.K28C259.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum577 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum577 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨51994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142326) =
      [(51992, 2), (51993, 2), (51994, 2)])

/-- Fully split scalar CSR row 142327, above 640691. -/
theorem row_142327 : ordinaryPi (FullData.A.row (142327 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 640691) := ⟨Elkies28.K28Z004.datum586.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142327 : Fin 149155) 640691
    Elkies28.K28Z004.datum586.translatedRoot Elkies28.K28Z004.datum587.translatedRoot Elkies28.K28Z004.datum588.translatedRoot
    Elkies28.K28Z004.datum586.exponent Elkies28.K28Z004.datum587.exponent Elkies28.K28Z004.datum588.exponent
    Elkies28.K28Z004.datum586.root Elkies28.K28Z004.datum587.root Elkies28.K28Z004.datum588.root
    52003 52004 52005
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum586 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum586 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum586 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum587 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum587 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum587 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum588 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum588 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum588 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52005, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142327) =
      [(52003, 2), (52004, 2), (52005, 2)])

/-- Fully split scalar CSR row 142328, above 640733. -/
theorem row_142328 : ordinaryPi (FullData.A.row (142328 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 640733) := ⟨Elkies28.K28Z004.datum590.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142328 : Fin 149155) 640733
    Elkies28.K28Z004.datum590.translatedRoot Elkies28.K28Z004.datum591.translatedRoot Elkies28.K28Z004.datum592.translatedRoot
    Elkies28.K28Z004.datum590.exponent Elkies28.K28Z004.datum591.exponent Elkies28.K28Z004.datum592.exponent
    Elkies28.K28Z004.datum590.root Elkies28.K28Z004.datum591.root Elkies28.K28Z004.datum592.root
    52007 52008 52009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum590 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum590 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum590 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum591 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum591 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum591 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum592 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum592 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum592 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142328) =
      [(52007, 2), (52008, 2), (52009, 2)])

/-- Fully split scalar CSR row 142329, above 640741. -/
theorem row_142329 : ordinaryPi (FullData.A.row (142329 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 640741) := ⟨Elkies28.K28Z004.datum593.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142329 : Fin 149155) 640741
    Elkies28.K28Z004.datum593.translatedRoot Elkies28.K28Z004.datum594.translatedRoot Elkies28.K28Z004.datum595.translatedRoot
    Elkies28.K28Z004.datum593.exponent Elkies28.K28Z004.datum594.exponent Elkies28.K28Z004.datum595.exponent
    Elkies28.K28Z004.datum593.root Elkies28.K28Z004.datum594.root Elkies28.K28Z004.datum595.root
    52010 52011 52012
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum593 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum593 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum593 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum594 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum594 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum594 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum595 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum595 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum595 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52012, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142329) =
      [(52010, 2), (52011, 2), (52012, 2)])

/-- Fully split scalar CSR row 142330, above 640907. -/
theorem row_142330 : ordinaryPi (FullData.A.row (142330 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 640907) := ⟨Elkies28.K28Z004.datum600.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142330 : Fin 149155) 640907
    Elkies28.K28Z004.datum600.translatedRoot Elkies28.K28Z004.datum601.translatedRoot Elkies28.K28Z004.datum602.translatedRoot
    Elkies28.K28Z004.datum600.exponent Elkies28.K28Z004.datum601.exponent Elkies28.K28Z004.datum602.exponent
    Elkies28.K28Z004.datum600.root Elkies28.K28Z004.datum601.root Elkies28.K28Z004.datum602.root
    52017 52018 52019
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum600 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum600 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum600 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum601 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum601 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum601 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum602 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum602 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum602 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52019, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142330) =
      [(52017, 2), (52018, 2), (52019, 2)])

/-- Fully split scalar CSR row 142331, above 641287. -/
theorem row_142331 : ordinaryPi (FullData.A.row (142331 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 641287) := ⟨Elkies28.K28Z004.datum619.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142331 : Fin 149155) 641287
    Elkies28.K28Z004.datum619.translatedRoot Elkies28.K28Z004.datum620.translatedRoot Elkies28.K28Z004.datum621.translatedRoot
    Elkies28.K28Z004.datum619.exponent Elkies28.K28Z004.datum620.exponent Elkies28.K28Z004.datum621.exponent
    Elkies28.K28Z004.datum619.root Elkies28.K28Z004.datum620.root Elkies28.K28Z004.datum621.root
    52036 52037 52038
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum619 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum619 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum619 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum620 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum620 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum620 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum621 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum621 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum621 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52038, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142331) =
      [(52036, 2), (52037, 2), (52038, 2)])

/-- Fully split scalar CSR row 142332, above 641519. -/
theorem row_142332 : ordinaryPi (FullData.A.row (142332 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 641519) := ⟨Elkies28.K28Z004.datum631.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142332 : Fin 149155) 641519
    Elkies28.K28Z004.datum631.translatedRoot Elkies28.K28Z004.datum632.translatedRoot Elkies28.K28Z004.datum633.translatedRoot
    Elkies28.K28Z004.datum631.exponent Elkies28.K28Z004.datum632.exponent Elkies28.K28Z004.datum633.exponent
    Elkies28.K28Z004.datum631.root Elkies28.K28Z004.datum632.root Elkies28.K28Z004.datum633.root
    52048 52049 52050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum631 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum631 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum631 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum632 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum632 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum632 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum633 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum633 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum633 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142332) =
      [(52048, 2), (52049, 2), (52050, 2)])

/-- Fully split scalar CSR row 142333, above 641623. -/
theorem row_142333 : ordinaryPi (FullData.A.row (142333 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 641623) := ⟨Elkies28.K28Z004.datum638.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142333 : Fin 149155) 641623
    Elkies28.K28Z004.datum638.translatedRoot Elkies28.K28Z004.datum639.translatedRoot Elkies28.K28Z004.datum640.translatedRoot
    Elkies28.K28Z004.datum638.exponent Elkies28.K28Z004.datum639.exponent Elkies28.K28Z004.datum640.exponent
    Elkies28.K28Z004.datum638.root Elkies28.K28Z004.datum639.root Elkies28.K28Z004.datum640.root
    52055 52056 52057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum638 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum638 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum638 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum639 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum639 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum639 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum640 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum640 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum640 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142333) =
      [(52055, 2), (52056, 2), (52057, 2)])

/-- Fully split scalar CSR row 142334, above 641791. -/
theorem row_142334 : ordinaryPi (FullData.A.row (142334 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 641791) := ⟨Elkies28.K28Z004.datum646.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142334 : Fin 149155) 641791
    Elkies28.K28Z004.datum646.translatedRoot Elkies28.K28Z004.datum647.translatedRoot Elkies28.K28Z004.datum648.translatedRoot
    Elkies28.K28Z004.datum646.exponent Elkies28.K28Z004.datum647.exponent Elkies28.K28Z004.datum648.exponent
    Elkies28.K28Z004.datum646.root Elkies28.K28Z004.datum647.root Elkies28.K28Z004.datum648.root
    52063 52064 52065
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum646 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum646 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum646 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum647 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum647 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum647 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum648 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum648 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum648 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52065, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142334) =
      [(52063, 2), (52064, 2), (52065, 2)])

/-- Fully split scalar CSR row 142335, above 641813. -/
theorem row_142335 : ordinaryPi (FullData.A.row (142335 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 641813) := ⟨Elkies28.K28Z004.datum650.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142335 : Fin 149155) 641813
    Elkies28.K28Z004.datum650.translatedRoot Elkies28.K28Z004.datum651.translatedRoot Elkies28.K28Z004.datum652.translatedRoot
    Elkies28.K28Z004.datum650.exponent Elkies28.K28Z004.datum651.exponent Elkies28.K28Z004.datum652.exponent
    Elkies28.K28Z004.datum650.root Elkies28.K28Z004.datum651.root Elkies28.K28Z004.datum652.root
    52067 52068 52069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum650 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum650 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum650 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum651 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum651 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum651 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum652 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum652 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum652 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142335) =
      [(52067, 2), (52068, 2), (52069, 2)])

/-- Fully split scalar CSR row 142336, above 641819. -/
theorem row_142336 : ordinaryPi (FullData.A.row (142336 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 641819) := ⟨Elkies28.K28Z004.datum653.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142336 : Fin 149155) 641819
    Elkies28.K28Z004.datum653.translatedRoot Elkies28.K28Z004.datum654.translatedRoot Elkies28.K28Z004.datum655.translatedRoot
    Elkies28.K28Z004.datum653.exponent Elkies28.K28Z004.datum654.exponent Elkies28.K28Z004.datum655.exponent
    Elkies28.K28Z004.datum653.root Elkies28.K28Z004.datum654.root Elkies28.K28Z004.datum655.root
    52070 52071 52072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum653 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum653 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum653 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum654 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum654 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum654 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum655 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum655 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum655 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142336) =
      [(52070, 2), (52071, 2), (52072, 2)])

/-- Fully split scalar CSR row 142337, above 641827. -/
theorem row_142337 : ordinaryPi (FullData.A.row (142337 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 641827) := ⟨Elkies28.K28Z004.datum656.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142337 : Fin 149155) 641827
    Elkies28.K28Z004.datum656.translatedRoot Elkies28.K28Z004.datum657.translatedRoot Elkies28.K28Z004.datum658.translatedRoot
    Elkies28.K28Z004.datum656.exponent Elkies28.K28Z004.datum657.exponent Elkies28.K28Z004.datum658.exponent
    Elkies28.K28Z004.datum656.root Elkies28.K28Z004.datum657.root Elkies28.K28Z004.datum658.root
    52073 52074 52075
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum656 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum656 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum656 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum657 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum657 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum657 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum658 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum658 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum658 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52075, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142337) =
      [(52073, 2), (52074, 2), (52075, 2)])

/-- Fully split scalar CSR row 142338, above 641909. -/
theorem row_142338 : ordinaryPi (FullData.A.row (142338 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 641909) := ⟨Elkies28.K28Z004.datum663.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142338 : Fin 149155) 641909
    Elkies28.K28Z004.datum663.translatedRoot Elkies28.K28Z004.datum664.translatedRoot Elkies28.K28Z004.datum665.translatedRoot
    Elkies28.K28Z004.datum663.exponent Elkies28.K28Z004.datum664.exponent Elkies28.K28Z004.datum665.exponent
    Elkies28.K28Z004.datum663.root Elkies28.K28Z004.datum664.root Elkies28.K28Z004.datum665.root
    52080 52081 52082
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum663 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum663 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum663 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum664 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum664 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum664 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum665 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum665 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum665 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52082, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142338) =
      [(52080, 2), (52081, 2), (52082, 2)])

/-- Fully split scalar CSR row 142339, above 641959. -/
theorem row_142339 : ordinaryPi (FullData.A.row (142339 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 641959) := ⟨Elkies28.K28Z004.datum668.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142339 : Fin 149155) 641959
    Elkies28.K28Z004.datum668.translatedRoot Elkies28.K28Z004.datum669.translatedRoot Elkies28.K28Z004.datum670.translatedRoot
    Elkies28.K28Z004.datum668.exponent Elkies28.K28Z004.datum669.exponent Elkies28.K28Z004.datum670.exponent
    Elkies28.K28Z004.datum668.root Elkies28.K28Z004.datum669.root Elkies28.K28Z004.datum670.root
    52085 52086 52087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum668 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum668 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum668 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum669 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum669 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum669 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum670 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum670 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum670 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142339) =
      [(52085, 2), (52086, 2), (52087, 2)])

/-- Fully split scalar CSR row 142340, above 642077. -/
theorem row_142340 : ordinaryPi (FullData.A.row (142340 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 642077) := ⟨Elkies28.K28Z004.datum674.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142340 : Fin 149155) 642077
    Elkies28.K28Z004.datum674.translatedRoot Elkies28.K28Z004.datum675.translatedRoot Elkies28.K28Z004.datum676.translatedRoot
    Elkies28.K28Z004.datum674.exponent Elkies28.K28Z004.datum675.exponent Elkies28.K28Z004.datum676.exponent
    Elkies28.K28Z004.datum674.root Elkies28.K28Z004.datum675.root Elkies28.K28Z004.datum676.root
    52091 52092 52093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum674 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum674 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum674 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum675 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum675 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum675 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum676 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum676 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum676 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142340) =
      [(52091, 2), (52092, 2), (52093, 2)])

/-- Fully split scalar CSR row 142341, above 642199. -/
theorem row_142341 : ordinaryPi (FullData.A.row (142341 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 642199) := ⟨Elkies28.K28Z004.datum681.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142341 : Fin 149155) 642199
    Elkies28.K28Z004.datum681.translatedRoot Elkies28.K28Z004.datum682.translatedRoot Elkies28.K28Z004.datum683.translatedRoot
    Elkies28.K28Z004.datum681.exponent Elkies28.K28Z004.datum682.exponent Elkies28.K28Z004.datum683.exponent
    Elkies28.K28Z004.datum681.root Elkies28.K28Z004.datum682.root Elkies28.K28Z004.datum683.root
    52098 52099 52100
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum681 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum681 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum681 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum682 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum682 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum682 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum683 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum683 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum683 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52100, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142341) =
      [(52098, 2), (52099, 2), (52100, 2)])

/-- Fully split scalar CSR row 142342, above 642223. -/
theorem row_142342 : ordinaryPi (FullData.A.row (142342 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 642223) := ⟨Elkies28.K28Z004.datum686.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142342 : Fin 149155) 642223
    Elkies28.K28Z004.datum686.translatedRoot Elkies28.K28Z004.datum687.translatedRoot Elkies28.K28Z004.datum688.translatedRoot
    Elkies28.K28Z004.datum686.exponent Elkies28.K28Z004.datum687.exponent Elkies28.K28Z004.datum688.exponent
    Elkies28.K28Z004.datum686.root Elkies28.K28Z004.datum687.root Elkies28.K28Z004.datum688.root
    52103 52104 52105
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum686 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum686 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum686 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum687 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum687 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum687 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum688 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum688 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum688 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52105, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142342) =
      [(52103, 2), (52104, 2), (52105, 2)])

/-- Fully split scalar CSR row 142343, above 642487. -/
theorem row_142343 : ordinaryPi (FullData.A.row (142343 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 642487) := ⟨Elkies28.K28Z004.datum700.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142343 : Fin 149155) 642487
    Elkies28.K28Z004.datum700.translatedRoot Elkies28.K28Z004.datum701.translatedRoot Elkies28.K28Z004.datum702.translatedRoot
    Elkies28.K28Z004.datum700.exponent Elkies28.K28Z004.datum701.exponent Elkies28.K28Z004.datum702.exponent
    Elkies28.K28Z004.datum700.root Elkies28.K28Z004.datum701.root Elkies28.K28Z004.datum702.root
    52117 52118 52119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum700 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum700 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum700 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum701 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum701 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum701 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum702 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum702 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum702 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142343) =
      [(52117, 2), (52118, 2), (52119, 2)])

/-- Fully split scalar CSR row 142344, above 642581. -/
theorem row_142344 : ordinaryPi (FullData.A.row (142344 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 642581) := ⟨Elkies28.K28Z004.datum705.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142344 : Fin 149155) 642581
    Elkies28.K28Z004.datum705.translatedRoot Elkies28.K28Z004.datum706.translatedRoot Elkies28.K28Z004.datum707.translatedRoot
    Elkies28.K28Z004.datum705.exponent Elkies28.K28Z004.datum706.exponent Elkies28.K28Z004.datum707.exponent
    Elkies28.K28Z004.datum705.root Elkies28.K28Z004.datum706.root Elkies28.K28Z004.datum707.root
    52122 52123 52124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum705 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum705 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum705 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum706 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum706 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum706 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum707 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum707 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum707 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142344) =
      [(52122, 2), (52123, 2), (52124, 2)])

/-- Fully split scalar CSR row 142345, above 642701. -/
theorem row_142345 : ordinaryPi (FullData.A.row (142345 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 642701) := ⟨Elkies28.K28Z004.datum711.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142345 : Fin 149155) 642701
    Elkies28.K28Z004.datum711.translatedRoot Elkies28.K28Z004.datum712.translatedRoot Elkies28.K28Z004.datum713.translatedRoot
    Elkies28.K28Z004.datum711.exponent Elkies28.K28Z004.datum712.exponent Elkies28.K28Z004.datum713.exponent
    Elkies28.K28Z004.datum711.root Elkies28.K28Z004.datum712.root Elkies28.K28Z004.datum713.root
    52128 52129 52130
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum711 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum711 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum711 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum712 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum712 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum712 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum713 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum713 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum713 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52130, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142345) =
      [(52128, 2), (52129, 2), (52130, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
