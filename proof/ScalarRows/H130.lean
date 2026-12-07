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
/-- Fully split scalar CSR row 146646, above 990211. -/
theorem row_146646 : ordinaryPi (FullData.A.row (146646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 990211) := ⟨Elkies28.K28Z030.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146646 : Fin 149155) 990211
    Elkies28.K28Z030.datum352.translatedRoot Elkies28.K28Z030.datum353.translatedRoot Elkies28.K28Z030.datum354.translatedRoot
    Elkies28.K28Z030.datum352.exponent Elkies28.K28Z030.datum353.exponent Elkies28.K28Z030.datum354.exponent
    Elkies28.K28Z030.datum352.root Elkies28.K28Z030.datum353.root Elkies28.K28Z030.datum354.root
    77769 77770 77771
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum352 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum352 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum352 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum353 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum353 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum353 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum354 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum354 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum354 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77771, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146646) =
      [(77769, 2), (77770, 2), (77771, 2)])

/-- Fully split scalar CSR row 146647, above 990313. -/
theorem row_146647 : ordinaryPi (FullData.A.row (146647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 990313) := ⟨Elkies28.K28Z030.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146647 : Fin 149155) 990313
    Elkies28.K28Z030.datum359.translatedRoot Elkies28.K28Z030.datum360.translatedRoot Elkies28.K28Z030.datum361.translatedRoot
    Elkies28.K28Z030.datum359.exponent Elkies28.K28Z030.datum360.exponent Elkies28.K28Z030.datum361.exponent
    Elkies28.K28Z030.datum359.root Elkies28.K28Z030.datum360.root Elkies28.K28Z030.datum361.root
    77776 77777 77778
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum359 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum359 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum359 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum360 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum360 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum360 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum361 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum361 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum361 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77778, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146647) =
      [(77776, 2), (77777, 2), (77778, 2)])

/-- Fully split scalar CSR row 146648, above 990323. -/
theorem row_146648 : ordinaryPi (FullData.A.row (146648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 990323) := ⟨Elkies28.K28Z030.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146648 : Fin 149155) 990323
    Elkies28.K28Z030.datum362.translatedRoot Elkies28.K28Z030.datum363.translatedRoot Elkies28.K28Z030.datum364.translatedRoot
    Elkies28.K28Z030.datum362.exponent Elkies28.K28Z030.datum363.exponent Elkies28.K28Z030.datum364.exponent
    Elkies28.K28Z030.datum362.root Elkies28.K28Z030.datum363.root Elkies28.K28Z030.datum364.root
    77779 77780 77781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum362 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum362 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum362 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum363 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum363 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum363 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum364 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum364 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum364 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146648) =
      [(77779, 2), (77780, 2), (77781, 2)])

/-- Fully split scalar CSR row 146649, above 990377. -/
theorem row_146649 : ordinaryPi (FullData.A.row (146649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 990377) := ⟨Elkies28.K28Z030.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146649 : Fin 149155) 990377
    Elkies28.K28Z030.datum368.translatedRoot Elkies28.K28Z030.datum369.translatedRoot Elkies28.K28Z030.datum370.translatedRoot
    Elkies28.K28Z030.datum368.exponent Elkies28.K28Z030.datum369.exponent Elkies28.K28Z030.datum370.exponent
    Elkies28.K28Z030.datum368.root Elkies28.K28Z030.datum369.root Elkies28.K28Z030.datum370.root
    77785 77786 77787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum368 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum368 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum368 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum369 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum369 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum369 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum370 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum370 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum370 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146649) =
      [(77785, 2), (77786, 2), (77787, 2)])

/-- Fully split scalar CSR row 146650, above 990389. -/
theorem row_146650 : ordinaryPi (FullData.A.row (146650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 990389) := ⟨Elkies28.K28Z030.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146650 : Fin 149155) 990389
    Elkies28.K28Z030.datum372.translatedRoot Elkies28.K28Z030.datum373.translatedRoot Elkies28.K28Z030.datum374.translatedRoot
    Elkies28.K28Z030.datum372.exponent Elkies28.K28Z030.datum373.exponent Elkies28.K28Z030.datum374.exponent
    Elkies28.K28Z030.datum372.root Elkies28.K28Z030.datum373.root Elkies28.K28Z030.datum374.root
    77789 77790 77791
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum372 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum372 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum372 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum373 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum373 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum373 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum374 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum374 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum374 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77791, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146650) =
      [(77789, 2), (77790, 2), (77791, 2)])

/-- Fully split scalar CSR row 146651, above 990487. -/
theorem row_146651 : ordinaryPi (FullData.A.row (146651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 990487) := ⟨Elkies28.K28Z030.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146651 : Fin 149155) 990487
    Elkies28.K28Z030.datum376.translatedRoot Elkies28.K28Z030.datum377.translatedRoot Elkies28.K28Z030.datum378.translatedRoot
    Elkies28.K28Z030.datum376.exponent Elkies28.K28Z030.datum377.exponent Elkies28.K28Z030.datum378.exponent
    Elkies28.K28Z030.datum376.root Elkies28.K28Z030.datum377.root Elkies28.K28Z030.datum378.root
    77793 77794 77795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum376 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum376 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum376 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum377 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum377 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum377 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum378 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum378 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum378 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146651) =
      [(77793, 2), (77794, 2), (77795, 2)])

/-- Fully split scalar CSR row 146652, above 990503. -/
theorem row_146652 : ordinaryPi (FullData.A.row (146652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 990503) := ⟨Elkies28.K28Z030.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146652 : Fin 149155) 990503
    Elkies28.K28Z030.datum379.translatedRoot Elkies28.K28Z030.datum380.translatedRoot Elkies28.K28Z030.datum381.translatedRoot
    Elkies28.K28Z030.datum379.exponent Elkies28.K28Z030.datum380.exponent Elkies28.K28Z030.datum381.exponent
    Elkies28.K28Z030.datum379.root Elkies28.K28Z030.datum380.root Elkies28.K28Z030.datum381.root
    77796 77797 77798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum379 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum379 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum379 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum380 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum380 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum380 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum381 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum381 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum381 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146652) =
      [(77796, 2), (77797, 2), (77798, 2)])

/-- Fully split scalar CSR row 146653, above 990797. -/
theorem row_146653 : ordinaryPi (FullData.A.row (146653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 990797) := ⟨Elkies28.K28Z030.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146653 : Fin 149155) 990797
    Elkies28.K28Z030.datum394.translatedRoot Elkies28.K28Z030.datum395.translatedRoot Elkies28.K28Z030.datum396.translatedRoot
    Elkies28.K28Z030.datum394.exponent Elkies28.K28Z030.datum395.exponent Elkies28.K28Z030.datum396.exponent
    Elkies28.K28Z030.datum394.root Elkies28.K28Z030.datum395.root Elkies28.K28Z030.datum396.root
    77811 77812 77813
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum394 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum394 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum394 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum395 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum395 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum395 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum396 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum396 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum396 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77813, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146653) =
      [(77811, 2), (77812, 2), (77813, 2)])

/-- Fully split scalar CSR row 146654, above 990799. -/
theorem row_146654 : ordinaryPi (FullData.A.row (146654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 990799) := ⟨Elkies28.K28Z030.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146654 : Fin 149155) 990799
    Elkies28.K28Z030.datum397.translatedRoot Elkies28.K28Z030.datum398.translatedRoot Elkies28.K28Z030.datum399.translatedRoot
    Elkies28.K28Z030.datum397.exponent Elkies28.K28Z030.datum398.exponent Elkies28.K28Z030.datum399.exponent
    Elkies28.K28Z030.datum397.root Elkies28.K28Z030.datum398.root Elkies28.K28Z030.datum399.root
    77814 77815 77816
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum397 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum397 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum397 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum398 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum398 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum398 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum399 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum399 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum399 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77816, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146654) =
      [(77814, 2), (77815, 2), (77816, 2)])

/-- Fully split scalar CSR row 146655, above 990917. -/
theorem row_146655 : ordinaryPi (FullData.A.row (146655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 990917) := ⟨Elkies28.K28Z030.datum405.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146655 : Fin 149155) 990917
    Elkies28.K28Z030.datum405.translatedRoot Elkies28.K28Z030.datum406.translatedRoot Elkies28.K28Z030.datum407.translatedRoot
    Elkies28.K28Z030.datum405.exponent Elkies28.K28Z030.datum406.exponent Elkies28.K28Z030.datum407.exponent
    Elkies28.K28Z030.datum405.root Elkies28.K28Z030.datum406.root Elkies28.K28Z030.datum407.root
    77822 77823 77824
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum405 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum405 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum405 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum406 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum406 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum406 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum407 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum407 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum407 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77824, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146655) =
      [(77822, 2), (77823, 2), (77824, 2)])

/-- Fully split scalar CSR row 146656, above 991037. -/
theorem row_146656 : ordinaryPi (FullData.A.row (146656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 991037) := ⟨Elkies28.K28Z030.datum416.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146656 : Fin 149155) 991037
    Elkies28.K28Z030.datum416.translatedRoot Elkies28.K28Z030.datum417.translatedRoot Elkies28.K28Z030.datum418.translatedRoot
    Elkies28.K28Z030.datum416.exponent Elkies28.K28Z030.datum417.exponent Elkies28.K28Z030.datum418.exponent
    Elkies28.K28Z030.datum416.root Elkies28.K28Z030.datum417.root Elkies28.K28Z030.datum418.root
    77833 77834 77835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum416 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum416 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum416 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum417 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum417 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum417 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum418 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum418 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum418 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146656) =
      [(77833, 2), (77834, 2), (77835, 2)])

/-- Fully split scalar CSR row 146657, above 991127. -/
theorem row_146657 : ordinaryPi (FullData.A.row (146657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 991127) := ⟨Elkies28.K28Z030.datum422.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146657 : Fin 149155) 991127
    Elkies28.K28Z030.datum422.translatedRoot Elkies28.K28Z030.datum423.translatedRoot Elkies28.K28Z030.datum424.translatedRoot
    Elkies28.K28Z030.datum422.exponent Elkies28.K28Z030.datum423.exponent Elkies28.K28Z030.datum424.exponent
    Elkies28.K28Z030.datum422.root Elkies28.K28Z030.datum423.root Elkies28.K28Z030.datum424.root
    77839 77840 77841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum422 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum422 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum422 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum423 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum423 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum423 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum424 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum424 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum424 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146657) =
      [(77839, 2), (77840, 2), (77841, 2)])

/-- Fully split scalar CSR row 146658, above 991129. -/
theorem row_146658 : ordinaryPi (FullData.A.row (146658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 991129) := ⟨Elkies28.K28Z030.datum425.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146658 : Fin 149155) 991129
    Elkies28.K28Z030.datum425.translatedRoot Elkies28.K28Z030.datum426.translatedRoot Elkies28.K28Z030.datum427.translatedRoot
    Elkies28.K28Z030.datum425.exponent Elkies28.K28Z030.datum426.exponent Elkies28.K28Z030.datum427.exponent
    Elkies28.K28Z030.datum425.root Elkies28.K28Z030.datum426.root Elkies28.K28Z030.datum427.root
    77842 77843 77844
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum425 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum425 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum425 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum426 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum426 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum426 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum427 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum427 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum427 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77844, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146658) =
      [(77842, 2), (77843, 2), (77844, 2)])

/-- Fully split scalar CSR row 146659, above 991223. -/
theorem row_146659 : ordinaryPi (FullData.A.row (146659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 991223) := ⟨Elkies28.K28Z030.datum431.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146659 : Fin 149155) 991223
    Elkies28.K28Z030.datum431.translatedRoot Elkies28.K28Z030.datum432.translatedRoot Elkies28.K28Z030.datum433.translatedRoot
    Elkies28.K28Z030.datum431.exponent Elkies28.K28Z030.datum432.exponent Elkies28.K28Z030.datum433.exponent
    Elkies28.K28Z030.datum431.root Elkies28.K28Z030.datum432.root Elkies28.K28Z030.datum433.root
    77848 77849 77850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum431 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum431 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum431 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum432 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum432 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum432 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum433 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum433 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum433 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146659) =
      [(77848, 2), (77849, 2), (77850, 2)])

/-- Fully split scalar CSR row 146660, above 991261. -/
theorem row_146660 : ordinaryPi (FullData.A.row (146660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 991261) := ⟨Elkies28.K28Z030.datum435.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146660 : Fin 149155) 991261
    Elkies28.K28Z030.datum435.translatedRoot Elkies28.K28Z030.datum436.translatedRoot Elkies28.K28Z030.datum437.translatedRoot
    Elkies28.K28Z030.datum435.exponent Elkies28.K28Z030.datum436.exponent Elkies28.K28Z030.datum437.exponent
    Elkies28.K28Z030.datum435.root Elkies28.K28Z030.datum436.root Elkies28.K28Z030.datum437.root
    77852 77853 77854
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum435 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum435 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum435 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum436 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum436 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum436 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum437 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum437 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum437 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77854, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146660) =
      [(77852, 2), (77853, 2), (77854, 2)])

/-- Fully split scalar CSR row 146661, above 991409. -/
theorem row_146661 : ordinaryPi (FullData.A.row (146661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 991409) := ⟨Elkies28.K28Z030.datum442.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146661 : Fin 149155) 991409
    Elkies28.K28Z030.datum442.translatedRoot Elkies28.K28Z030.datum443.translatedRoot Elkies28.K28Z030.datum444.translatedRoot
    Elkies28.K28Z030.datum442.exponent Elkies28.K28Z030.datum443.exponent Elkies28.K28Z030.datum444.exponent
    Elkies28.K28Z030.datum442.root Elkies28.K28Z030.datum443.root Elkies28.K28Z030.datum444.root
    77859 77860 77861
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum442 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum442 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum442 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum443 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum443 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum443 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum444 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum444 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum444 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77861, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146661) =
      [(77859, 2), (77860, 2), (77861, 2)])

/-- Fully split scalar CSR row 146662, above 991429. -/
theorem row_146662 : ordinaryPi (FullData.A.row (146662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 991429) := ⟨Elkies28.K28Z030.datum445.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146662 : Fin 149155) 991429
    Elkies28.K28Z030.datum445.translatedRoot Elkies28.K28Z030.datum446.translatedRoot Elkies28.K28Z030.datum447.translatedRoot
    Elkies28.K28Z030.datum445.exponent Elkies28.K28Z030.datum446.exponent Elkies28.K28Z030.datum447.exponent
    Elkies28.K28Z030.datum445.root Elkies28.K28Z030.datum446.root Elkies28.K28Z030.datum447.root
    77862 77863 77864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum445 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum445 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum445 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum446 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum446 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum446 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum447 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum447 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum447 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146662) =
      [(77862, 2), (77863, 2), (77864, 2)])

/-- Fully split scalar CSR row 146663, above 991447. -/
theorem row_146663 : ordinaryPi (FullData.A.row (146663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 991447) := ⟨Elkies28.K28Z030.datum448.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146663 : Fin 149155) 991447
    Elkies28.K28Z030.datum448.translatedRoot Elkies28.K28Z030.datum449.translatedRoot Elkies28.K28Z030.datum450.translatedRoot
    Elkies28.K28Z030.datum448.exponent Elkies28.K28Z030.datum449.exponent Elkies28.K28Z030.datum450.exponent
    Elkies28.K28Z030.datum448.root Elkies28.K28Z030.datum449.root Elkies28.K28Z030.datum450.root
    77865 77866 77867
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum448 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum448 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum448 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum449 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum449 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum449 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum450 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum450 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum450 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77867, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146663) =
      [(77865, 2), (77866, 2), (77867, 2)])

/-- Fully split scalar CSR row 146664, above 991547. -/
theorem row_146664 : ordinaryPi (FullData.A.row (146664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 991547) := ⟨Elkies28.K28Z030.datum455.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146664 : Fin 149155) 991547
    Elkies28.K28Z030.datum455.translatedRoot Elkies28.K28Z030.datum456.translatedRoot Elkies28.K28Z030.datum457.translatedRoot
    Elkies28.K28Z030.datum455.exponent Elkies28.K28Z030.datum456.exponent Elkies28.K28Z030.datum457.exponent
    Elkies28.K28Z030.datum455.root Elkies28.K28Z030.datum456.root Elkies28.K28Z030.datum457.root
    77872 77873 77874
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum455 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum455 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum455 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum456 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum456 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum456 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum457 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum457 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum457 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77874, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146664) =
      [(77872, 2), (77873, 2), (77874, 2)])

/-- Fully split scalar CSR row 146665, above 991643. -/
theorem row_146665 : ordinaryPi (FullData.A.row (146665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 991643) := ⟨Elkies28.K28Z030.datum462.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146665 : Fin 149155) 991643
    Elkies28.K28Z030.datum462.translatedRoot Elkies28.K28Z030.datum463.translatedRoot Elkies28.K28Z030.datum464.translatedRoot
    Elkies28.K28Z030.datum462.exponent Elkies28.K28Z030.datum463.exponent Elkies28.K28Z030.datum464.exponent
    Elkies28.K28Z030.datum462.root Elkies28.K28Z030.datum463.root Elkies28.K28Z030.datum464.root
    77879 77880 77881
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum462 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum462 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum462 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum463 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum463 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum463 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum464 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum464 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum464 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77881, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146665) =
      [(77879, 2), (77880, 2), (77881, 2)])

/-- Fully split scalar CSR row 146666, above 991811. -/
theorem row_146666 : ordinaryPi (FullData.A.row (146666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 991811) := ⟨Elkies28.K28Z030.datum471.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146666 : Fin 149155) 991811
    Elkies28.K28Z030.datum471.translatedRoot Elkies28.K28Z030.datum472.translatedRoot Elkies28.K28Z030.datum473.translatedRoot
    Elkies28.K28Z030.datum471.exponent Elkies28.K28Z030.datum472.exponent Elkies28.K28Z030.datum473.exponent
    Elkies28.K28Z030.datum471.root Elkies28.K28Z030.datum472.root Elkies28.K28Z030.datum473.root
    77888 77889 77890
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum471 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum471 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum471 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum472 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum472 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum472 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum473 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum473 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum473 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77890, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146666) =
      [(77888, 2), (77889, 2), (77890, 2)])

/-- Fully split scalar CSR row 146667, above 991867. -/
theorem row_146667 : ordinaryPi (FullData.A.row (146667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 991867) := ⟨Elkies28.K28Z030.datum474.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146667 : Fin 149155) 991867
    Elkies28.K28Z030.datum474.translatedRoot Elkies28.K28Z030.datum475.translatedRoot Elkies28.K28Z030.datum476.translatedRoot
    Elkies28.K28Z030.datum474.exponent Elkies28.K28Z030.datum475.exponent Elkies28.K28Z030.datum476.exponent
    Elkies28.K28Z030.datum474.root Elkies28.K28Z030.datum475.root Elkies28.K28Z030.datum476.root
    77891 77892 77893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum474 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum474 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum474 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum475 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum475 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum475 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum476 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum476 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum476 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146667) =
      [(77891, 2), (77892, 2), (77893, 2)])

/-- Fully split scalar CSR row 146668, above 991973. -/
theorem row_146668 : ordinaryPi (FullData.A.row (146668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 991973) := ⟨Elkies28.K28Z030.datum484.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146668 : Fin 149155) 991973
    Elkies28.K28Z030.datum484.translatedRoot Elkies28.K28Z030.datum485.translatedRoot Elkies28.K28Z030.datum486.translatedRoot
    Elkies28.K28Z030.datum484.exponent Elkies28.K28Z030.datum485.exponent Elkies28.K28Z030.datum486.exponent
    Elkies28.K28Z030.datum484.root Elkies28.K28Z030.datum485.root Elkies28.K28Z030.datum486.root
    77901 77902 77903
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum484 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum484 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum484 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum485 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum485 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum485 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum486 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum486 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum486 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77903, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146668) =
      [(77901, 2), (77902, 2), (77903, 2)])

/-- Fully split scalar CSR row 146669, above 991979. -/
theorem row_146669 : ordinaryPi (FullData.A.row (146669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 991979) := ⟨Elkies28.K28Z030.datum487.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146669 : Fin 149155) 991979
    Elkies28.K28Z030.datum487.translatedRoot Elkies28.K28Z030.datum488.translatedRoot Elkies28.K28Z030.datum489.translatedRoot
    Elkies28.K28Z030.datum487.exponent Elkies28.K28Z030.datum488.exponent Elkies28.K28Z030.datum489.exponent
    Elkies28.K28Z030.datum487.root Elkies28.K28Z030.datum488.root Elkies28.K28Z030.datum489.root
    77904 77905 77906
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum487 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum487 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum487 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum488 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum488 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum488 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum489 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum489 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum489 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77906, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146669) =
      [(77904, 2), (77905, 2), (77906, 2)])

/-- Fully split scalar CSR row 146670, above 992141. -/
theorem row_146670 : ordinaryPi (FullData.A.row (146670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 992141) := ⟨Elkies28.K28Z030.datum495.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146670 : Fin 149155) 992141
    Elkies28.K28Z030.datum495.translatedRoot Elkies28.K28Z030.datum496.translatedRoot Elkies28.K28Z030.datum497.translatedRoot
    Elkies28.K28Z030.datum495.exponent Elkies28.K28Z030.datum496.exponent Elkies28.K28Z030.datum497.exponent
    Elkies28.K28Z030.datum495.root Elkies28.K28Z030.datum496.root Elkies28.K28Z030.datum497.root
    77912 77913 77914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum495 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum495 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum495 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum496 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum496 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum496 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum497 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum497 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum497 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146670) =
      [(77912, 2), (77913, 2), (77914, 2)])

/-- Fully split scalar CSR row 146671, above 992179. -/
theorem row_146671 : ordinaryPi (FullData.A.row (146671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 992179) := ⟨Elkies28.K28Z030.datum499.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146671 : Fin 149155) 992179
    Elkies28.K28Z030.datum499.translatedRoot Elkies28.K28Z030.datum500.translatedRoot Elkies28.K28Z030.datum501.translatedRoot
    Elkies28.K28Z030.datum499.exponent Elkies28.K28Z030.datum500.exponent Elkies28.K28Z030.datum501.exponent
    Elkies28.K28Z030.datum499.root Elkies28.K28Z030.datum500.root Elkies28.K28Z030.datum501.root
    77916 77917 77918
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum499 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum499 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum499 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum500 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum500 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum500 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum501 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum501 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum501 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77918, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146671) =
      [(77916, 2), (77917, 2), (77918, 2)])

/-- Fully split scalar CSR row 146672, above 992249. -/
theorem row_146672 : ordinaryPi (FullData.A.row (146672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 992249) := ⟨Elkies28.K28Z030.datum504.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146672 : Fin 149155) 992249
    Elkies28.K28Z030.datum504.translatedRoot Elkies28.K28Z030.datum505.translatedRoot Elkies28.K28Z030.datum506.translatedRoot
    Elkies28.K28Z030.datum504.exponent Elkies28.K28Z030.datum505.exponent Elkies28.K28Z030.datum506.exponent
    Elkies28.K28Z030.datum504.root Elkies28.K28Z030.datum505.root Elkies28.K28Z030.datum506.root
    77921 77922 77923
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum504 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum504 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum504 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum505 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum505 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum505 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum506 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum506 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum506 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77923, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146672) =
      [(77921, 2), (77922, 2), (77923, 2)])

/-- Fully split scalar CSR row 146673, above 992363. -/
theorem row_146673 : ordinaryPi (FullData.A.row (146673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 992363) := ⟨Elkies28.K28Z030.datum510.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146673 : Fin 149155) 992363
    Elkies28.K28Z030.datum510.translatedRoot Elkies28.K28Z030.datum511.translatedRoot Elkies28.K28Z030.datum512.translatedRoot
    Elkies28.K28Z030.datum510.exponent Elkies28.K28Z030.datum511.exponent Elkies28.K28Z030.datum512.exponent
    Elkies28.K28Z030.datum510.root Elkies28.K28Z030.datum511.root Elkies28.K28Z030.datum512.root
    77927 77928 77929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum510 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum510 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum510 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum511 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum511 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum511 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum512 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum512 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum512 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146673) =
      [(77927, 2), (77928, 2), (77929, 2)])

/-- Fully split scalar CSR row 146674, above 992393. -/
theorem row_146674 : ordinaryPi (FullData.A.row (146674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 992393) := ⟨Elkies28.K28Z030.datum514.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146674 : Fin 149155) 992393
    Elkies28.K28Z030.datum514.translatedRoot Elkies28.K28Z030.datum515.translatedRoot Elkies28.K28Z030.datum516.translatedRoot
    Elkies28.K28Z030.datum514.exponent Elkies28.K28Z030.datum515.exponent Elkies28.K28Z030.datum516.exponent
    Elkies28.K28Z030.datum514.root Elkies28.K28Z030.datum515.root Elkies28.K28Z030.datum516.root
    77931 77932 77933
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum514 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum514 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum514 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum515 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum515 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum515 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum516 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum516 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum516 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77933, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146674) =
      [(77931, 2), (77932, 2), (77933, 2)])

/-- Fully split scalar CSR row 146675, above 992521. -/
theorem row_146675 : ordinaryPi (FullData.A.row (146675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 992521) := ⟨Elkies28.K28Z030.datum522.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146675 : Fin 149155) 992521
    Elkies28.K28Z030.datum522.translatedRoot Elkies28.K28Z030.datum523.translatedRoot Elkies28.K28Z030.datum524.translatedRoot
    Elkies28.K28Z030.datum522.exponent Elkies28.K28Z030.datum523.exponent Elkies28.K28Z030.datum524.exponent
    Elkies28.K28Z030.datum522.root Elkies28.K28Z030.datum523.root Elkies28.K28Z030.datum524.root
    77939 77940 77941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum522 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum522 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum522 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum523 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum523 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum523 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum524 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum524 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum524 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146675) =
      [(77939, 2), (77940, 2), (77941, 2)])

/-- Fully split scalar CSR row 146676, above 992561. -/
theorem row_146676 : ordinaryPi (FullData.A.row (146676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 992561) := ⟨Elkies28.K28Z030.datum527.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146676 : Fin 149155) 992561
    Elkies28.K28Z030.datum527.translatedRoot Elkies28.K28Z030.datum528.translatedRoot Elkies28.K28Z030.datum529.translatedRoot
    Elkies28.K28Z030.datum527.exponent Elkies28.K28Z030.datum528.exponent Elkies28.K28Z030.datum529.exponent
    Elkies28.K28Z030.datum527.root Elkies28.K28Z030.datum528.root Elkies28.K28Z030.datum529.root
    77944 77945 77946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum527 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum527 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum527 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum528 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum528 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum528 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum529 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum529 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum529 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146676) =
      [(77944, 2), (77945, 2), (77946, 2)])

/-- Fully split scalar CSR row 146677, above 992659. -/
theorem row_146677 : ordinaryPi (FullData.A.row (146677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 992659) := ⟨Elkies28.K28Z030.datum531.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146677 : Fin 149155) 992659
    Elkies28.K28Z030.datum531.translatedRoot Elkies28.K28Z030.datum532.translatedRoot Elkies28.K28Z030.datum533.translatedRoot
    Elkies28.K28Z030.datum531.exponent Elkies28.K28Z030.datum532.exponent Elkies28.K28Z030.datum533.exponent
    Elkies28.K28Z030.datum531.root Elkies28.K28Z030.datum532.root Elkies28.K28Z030.datum533.root
    77948 77949 77950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum531 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum531 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum531 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum532 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum532 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum532 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum533 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum533 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum533 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146677) =
      [(77948, 2), (77949, 2), (77950, 2)])

/-- Fully split scalar CSR row 146678, above 993323. -/
theorem row_146678 : ordinaryPi (FullData.A.row (146678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 993323) := ⟨Elkies28.K28Z030.datum561.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146678 : Fin 149155) 993323
    Elkies28.K28Z030.datum561.translatedRoot Elkies28.K28Z030.datum562.translatedRoot Elkies28.K28Z030.datum563.translatedRoot
    Elkies28.K28Z030.datum561.exponent Elkies28.K28Z030.datum562.exponent Elkies28.K28Z030.datum563.exponent
    Elkies28.K28Z030.datum561.root Elkies28.K28Z030.datum562.root Elkies28.K28Z030.datum563.root
    77978 77979 77980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum561 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum561 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum561 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum562 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum562 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum562 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum563 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum563 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum563 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146678) =
      [(77978, 2), (77979, 2), (77980, 2)])

/-- Fully split scalar CSR row 146679, above 993401. -/
theorem row_146679 : ordinaryPi (FullData.A.row (146679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 993401) := ⟨Elkies28.K28Z030.datum567.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146679 : Fin 149155) 993401
    Elkies28.K28Z030.datum567.translatedRoot Elkies28.K28Z030.datum568.translatedRoot Elkies28.K28Z030.datum569.translatedRoot
    Elkies28.K28Z030.datum567.exponent Elkies28.K28Z030.datum568.exponent Elkies28.K28Z030.datum569.exponent
    Elkies28.K28Z030.datum567.root Elkies28.K28Z030.datum568.root Elkies28.K28Z030.datum569.root
    77984 77985 77986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum567 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum567 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum567 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum568 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum568 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum568 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum569 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum569 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum569 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146679) =
      [(77984, 2), (77985, 2), (77986, 2)])

/-- Fully split scalar CSR row 146680, above 993527. -/
theorem row_146680 : ordinaryPi (FullData.A.row (146680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 993527) := ⟨Elkies28.K28Z030.datum578.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146680 : Fin 149155) 993527
    Elkies28.K28Z030.datum578.translatedRoot Elkies28.K28Z030.datum579.translatedRoot Elkies28.K28Z030.datum580.translatedRoot
    Elkies28.K28Z030.datum578.exponent Elkies28.K28Z030.datum579.exponent Elkies28.K28Z030.datum580.exponent
    Elkies28.K28Z030.datum578.root Elkies28.K28Z030.datum579.root Elkies28.K28Z030.datum580.root
    77995 77996 77997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum578 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum578 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum578 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum579 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum579 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum579 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum580 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum580 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum580 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146680) =
      [(77995, 2), (77996, 2), (77997, 2)])

/-- Fully split scalar CSR row 146681, above 993557. -/
theorem row_146681 : ordinaryPi (FullData.A.row (146681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 993557) := ⟨Elkies28.K28Z030.datum582.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146681 : Fin 149155) 993557
    Elkies28.K28Z030.datum582.translatedRoot Elkies28.K28Z030.datum583.translatedRoot Elkies28.K28Z030.datum584.translatedRoot
    Elkies28.K28Z030.datum582.exponent Elkies28.K28Z030.datum583.exponent Elkies28.K28Z030.datum584.exponent
    Elkies28.K28Z030.datum582.root Elkies28.K28Z030.datum583.root Elkies28.K28Z030.datum584.root
    77999 78000 78001
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum582 ∈ Elkies28.K28C389.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum582 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum582 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum583 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum583 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum583 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum584 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum584 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum584 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78001, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146681) =
      [(77999, 2), (78000, 2), (78001, 2)])

/-- Fully split scalar CSR row 146682, above 993589. -/
theorem row_146682 : ordinaryPi (FullData.A.row (146682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 993589) := ⟨Elkies28.K28Z030.datum585.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146682 : Fin 149155) 993589
    Elkies28.K28Z030.datum585.translatedRoot Elkies28.K28Z030.datum586.translatedRoot Elkies28.K28Z030.datum587.translatedRoot
    Elkies28.K28Z030.datum585.exponent Elkies28.K28Z030.datum586.exponent Elkies28.K28Z030.datum587.exponent
    Elkies28.K28Z030.datum585.root Elkies28.K28Z030.datum586.root Elkies28.K28Z030.datum587.root
    78002 78003 78004
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum585 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum585 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum585 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum586 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum586 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum586 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum587 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum587 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum587 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78004, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146682) =
      [(78002, 2), (78003, 2), (78004, 2)])

/-- Fully split scalar CSR row 146683, above 993679. -/
theorem row_146683 : ordinaryPi (FullData.A.row (146683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 993679) := ⟨Elkies28.K28Z030.datum590.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146683 : Fin 149155) 993679
    Elkies28.K28Z030.datum590.translatedRoot Elkies28.K28Z030.datum591.translatedRoot Elkies28.K28Z030.datum592.translatedRoot
    Elkies28.K28Z030.datum590.exponent Elkies28.K28Z030.datum591.exponent Elkies28.K28Z030.datum592.exponent
    Elkies28.K28Z030.datum590.root Elkies28.K28Z030.datum591.root Elkies28.K28Z030.datum592.root
    78007 78008 78009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum590 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum590 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum590 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum591 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum591 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum591 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum592 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum592 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum592 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146683) =
      [(78007, 2), (78008, 2), (78009, 2)])

/-- Fully split scalar CSR row 146684, above 993703. -/
theorem row_146684 : ordinaryPi (FullData.A.row (146684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 993703) := ⟨Elkies28.K28Z030.datum594.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146684 : Fin 149155) 993703
    Elkies28.K28Z030.datum594.translatedRoot Elkies28.K28Z030.datum595.translatedRoot Elkies28.K28Z030.datum596.translatedRoot
    Elkies28.K28Z030.datum594.exponent Elkies28.K28Z030.datum595.exponent Elkies28.K28Z030.datum596.exponent
    Elkies28.K28Z030.datum594.root Elkies28.K28Z030.datum595.root Elkies28.K28Z030.datum596.root
    78011 78012 78013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum594 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum594 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum594 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum595 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum595 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum595 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum596 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum596 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum596 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146684) =
      [(78011, 2), (78012, 2), (78013, 2)])

/-- Fully split scalar CSR row 146685, above 993781. -/
theorem row_146685 : ordinaryPi (FullData.A.row (146685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 993781) := ⟨Elkies28.K28Z030.datum598.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146685 : Fin 149155) 993781
    Elkies28.K28Z030.datum598.translatedRoot Elkies28.K28Z030.datum599.translatedRoot Elkies28.K28Z030.datum600.translatedRoot
    Elkies28.K28Z030.datum598.exponent Elkies28.K28Z030.datum599.exponent Elkies28.K28Z030.datum600.exponent
    Elkies28.K28Z030.datum598.root Elkies28.K28Z030.datum599.root Elkies28.K28Z030.datum600.root
    78015 78016 78017
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum598 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum598 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum598 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum599 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum599 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum599 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum600 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum600 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum600 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78017, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146685) =
      [(78015, 2), (78016, 2), (78017, 2)])

/-- Fully split scalar CSR row 146686, above 993869. -/
theorem row_146686 : ordinaryPi (FullData.A.row (146686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 993869) := ⟨Elkies28.K28Z030.datum603.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146686 : Fin 149155) 993869
    Elkies28.K28Z030.datum603.translatedRoot Elkies28.K28Z030.datum604.translatedRoot Elkies28.K28Z030.datum605.translatedRoot
    Elkies28.K28Z030.datum603.exponent Elkies28.K28Z030.datum604.exponent Elkies28.K28Z030.datum605.exponent
    Elkies28.K28Z030.datum603.root Elkies28.K28Z030.datum604.root Elkies28.K28Z030.datum605.root
    78020 78021 78022
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum603 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum603 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum603 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum604 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum604 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum604 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum605 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum605 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum605 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78022, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146686) =
      [(78020, 2), (78021, 2), (78022, 2)])

/-- Fully split scalar CSR row 146687, above 993961. -/
theorem row_146687 : ordinaryPi (FullData.A.row (146687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 993961) := ⟨Elkies28.K28Z030.datum610.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146687 : Fin 149155) 993961
    Elkies28.K28Z030.datum610.translatedRoot Elkies28.K28Z030.datum611.translatedRoot Elkies28.K28Z030.datum612.translatedRoot
    Elkies28.K28Z030.datum610.exponent Elkies28.K28Z030.datum611.exponent Elkies28.K28Z030.datum612.exponent
    Elkies28.K28Z030.datum610.root Elkies28.K28Z030.datum611.root Elkies28.K28Z030.datum612.root
    78027 78028 78029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum610 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum610 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum610 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum611 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum611 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum611 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum612 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum612 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum612 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146687) =
      [(78027, 2), (78028, 2), (78029, 2)])

/-- Fully split scalar CSR row 146688, above 993997. -/
theorem row_146688 : ordinaryPi (FullData.A.row (146688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 993997) := ⟨Elkies28.K28Z030.datum614.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146688 : Fin 149155) 993997
    Elkies28.K28Z030.datum614.translatedRoot Elkies28.K28Z030.datum615.translatedRoot Elkies28.K28Z030.datum616.translatedRoot
    Elkies28.K28Z030.datum614.exponent Elkies28.K28Z030.datum615.exponent Elkies28.K28Z030.datum616.exponent
    Elkies28.K28Z030.datum614.root Elkies28.K28Z030.datum615.root Elkies28.K28Z030.datum616.root
    78031 78032 78033
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum614 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum614 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum614 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum614 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum614 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum615 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum615 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum615 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum616 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum616 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum616 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78033, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146688) =
      [(78031, 2), (78032, 2), (78033, 2)])

/-- Fully split scalar CSR row 146689, above 994013. -/
theorem row_146689 : ordinaryPi (FullData.A.row (146689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 994013) := ⟨Elkies28.K28Z030.datum617.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146689 : Fin 149155) 994013
    Elkies28.K28Z030.datum617.translatedRoot Elkies28.K28Z030.datum618.translatedRoot Elkies28.K28Z030.datum619.translatedRoot
    Elkies28.K28Z030.datum617.exponent Elkies28.K28Z030.datum618.exponent Elkies28.K28Z030.datum619.exponent
    Elkies28.K28Z030.datum617.root Elkies28.K28Z030.datum618.root Elkies28.K28Z030.datum619.root
    78034 78035 78036
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum617 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum617 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum617 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum618 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum618 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum618 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum619 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum619 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum619 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78036, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146689) =
      [(78034, 2), (78035, 2), (78036, 2)])

/-- Fully split scalar CSR row 146690, above 994087. -/
theorem row_146690 : ordinaryPi (FullData.A.row (146690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 994087) := ⟨Elkies28.K28Z030.datum624.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146690 : Fin 149155) 994087
    Elkies28.K28Z030.datum624.translatedRoot Elkies28.K28Z030.datum625.translatedRoot Elkies28.K28Z030.datum626.translatedRoot
    Elkies28.K28Z030.datum624.exponent Elkies28.K28Z030.datum625.exponent Elkies28.K28Z030.datum626.exponent
    Elkies28.K28Z030.datum624.root Elkies28.K28Z030.datum625.root Elkies28.K28Z030.datum626.root
    78041 78042 78043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum624 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum624 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum624 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum625 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum625 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum625 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum626 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum626 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum626 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146690) =
      [(78041, 2), (78042, 2), (78043, 2)])

/-- Fully split scalar CSR row 146691, above 994163. -/
theorem row_146691 : ordinaryPi (FullData.A.row (146691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 994163) := ⟨Elkies28.K28Z030.datum629.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146691 : Fin 149155) 994163
    Elkies28.K28Z030.datum629.translatedRoot Elkies28.K28Z030.datum630.translatedRoot Elkies28.K28Z030.datum631.translatedRoot
    Elkies28.K28Z030.datum629.exponent Elkies28.K28Z030.datum630.exponent Elkies28.K28Z030.datum631.exponent
    Elkies28.K28Z030.datum629.root Elkies28.K28Z030.datum630.root Elkies28.K28Z030.datum631.root
    78046 78047 78048
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum629 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum629 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum629 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum630 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum630 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum630 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum631 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum631 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum631 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78048, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146691) =
      [(78046, 2), (78047, 2), (78048, 2)])

/-- Fully split scalar CSR row 146692, above 994237. -/
theorem row_146692 : ordinaryPi (FullData.A.row (146692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 994237) := ⟨Elkies28.K28Z030.datum634.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146692 : Fin 149155) 994237
    Elkies28.K28Z030.datum634.translatedRoot Elkies28.K28Z030.datum635.translatedRoot Elkies28.K28Z030.datum636.translatedRoot
    Elkies28.K28Z030.datum634.exponent Elkies28.K28Z030.datum635.exponent Elkies28.K28Z030.datum636.exponent
    Elkies28.K28Z030.datum634.root Elkies28.K28Z030.datum635.root Elkies28.K28Z030.datum636.root
    78051 78052 78053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum634 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum634 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum634 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum635 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum635 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum635 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum636 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum636 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum636 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146692) =
      [(78051, 2), (78052, 2), (78053, 2)])

/-- Fully split scalar CSR row 146693, above 994321. -/
theorem row_146693 : ordinaryPi (FullData.A.row (146693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 994321) := ⟨Elkies28.K28Z030.datum639.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146693 : Fin 149155) 994321
    Elkies28.K28Z030.datum639.translatedRoot Elkies28.K28Z030.datum640.translatedRoot Elkies28.K28Z030.datum641.translatedRoot
    Elkies28.K28Z030.datum639.exponent Elkies28.K28Z030.datum640.exponent Elkies28.K28Z030.datum641.exponent
    Elkies28.K28Z030.datum639.root Elkies28.K28Z030.datum640.root Elkies28.K28Z030.datum641.root
    78056 78057 78058
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum639 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum639 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum639 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum640 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum640 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum640 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum641 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum641 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum641 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78058, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146693) =
      [(78056, 2), (78057, 2), (78058, 2)])

/-- Fully split scalar CSR row 146694, above 994339. -/
theorem row_146694 : ordinaryPi (FullData.A.row (146694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 994339) := ⟨Elkies28.K28Z030.datum642.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146694 : Fin 149155) 994339
    Elkies28.K28Z030.datum642.translatedRoot Elkies28.K28Z030.datum643.translatedRoot Elkies28.K28Z030.datum644.translatedRoot
    Elkies28.K28Z030.datum642.exponent Elkies28.K28Z030.datum643.exponent Elkies28.K28Z030.datum644.exponent
    Elkies28.K28Z030.datum642.root Elkies28.K28Z030.datum643.root Elkies28.K28Z030.datum644.root
    78059 78060 78061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum642 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum642 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum642 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum643 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum643 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum643 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum644 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum644 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum644 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146694) =
      [(78059, 2), (78060, 2), (78061, 2)])

/-- Fully split scalar CSR row 146695, above 994369. -/
theorem row_146695 : ordinaryPi (FullData.A.row (146695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 994369) := ⟨Elkies28.K28Z030.datum645.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146695 : Fin 149155) 994369
    Elkies28.K28Z030.datum645.translatedRoot Elkies28.K28Z030.datum646.translatedRoot Elkies28.K28Z030.datum647.translatedRoot
    Elkies28.K28Z030.datum645.exponent Elkies28.K28Z030.datum646.exponent Elkies28.K28Z030.datum647.exponent
    Elkies28.K28Z030.datum645.root Elkies28.K28Z030.datum646.root Elkies28.K28Z030.datum647.root
    78062 78063 78064
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum645 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum645 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum645 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum646 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum646 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum646 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum647 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum647 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum647 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78064, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146695) =
      [(78062, 2), (78063, 2), (78064, 2)])

/-- Fully split scalar CSR row 146696, above 994393. -/
theorem row_146696 : ordinaryPi (FullData.A.row (146696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 994393) := ⟨Elkies28.K28Z030.datum649.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146696 : Fin 149155) 994393
    Elkies28.K28Z030.datum649.translatedRoot Elkies28.K28Z030.datum650.translatedRoot Elkies28.K28Z030.datum651.translatedRoot
    Elkies28.K28Z030.datum649.exponent Elkies28.K28Z030.datum650.exponent Elkies28.K28Z030.datum651.exponent
    Elkies28.K28Z030.datum649.root Elkies28.K28Z030.datum650.root Elkies28.K28Z030.datum651.root
    78066 78067 78068
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum649 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum649 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum649 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum650 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum650 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum650 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum651 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum651 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum651 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78068, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146696) =
      [(78066, 2), (78067, 2), (78068, 2)])

/-- Fully split scalar CSR row 146697, above 994453. -/
theorem row_146697 : ordinaryPi (FullData.A.row (146697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 994453) := ⟨Elkies28.K28Z030.datum653.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146697 : Fin 149155) 994453
    Elkies28.K28Z030.datum653.translatedRoot Elkies28.K28Z030.datum654.translatedRoot Elkies28.K28Z030.datum655.translatedRoot
    Elkies28.K28Z030.datum653.exponent Elkies28.K28Z030.datum654.exponent Elkies28.K28Z030.datum655.exponent
    Elkies28.K28Z030.datum653.root Elkies28.K28Z030.datum654.root Elkies28.K28Z030.datum655.root
    78070 78071 78072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum653 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum653 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum653 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum654 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum654 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum654 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum655 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum655 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum655 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146697) =
      [(78070, 2), (78071, 2), (78072, 2)])

/-- Fully split scalar CSR row 146698, above 994489. -/
theorem row_146698 : ordinaryPi (FullData.A.row (146698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 994489) := ⟨Elkies28.K28Z030.datum658.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146698 : Fin 149155) 994489
    Elkies28.K28Z030.datum658.translatedRoot Elkies28.K28Z030.datum659.translatedRoot Elkies28.K28Z030.datum660.translatedRoot
    Elkies28.K28Z030.datum658.exponent Elkies28.K28Z030.datum659.exponent Elkies28.K28Z030.datum660.exponent
    Elkies28.K28Z030.datum658.root Elkies28.K28Z030.datum659.root Elkies28.K28Z030.datum660.root
    78075 78076 78077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum658 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum658 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum658 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum659 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum659 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum659 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum660 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum660 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum660 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146698) =
      [(78075, 2), (78076, 2), (78077, 2)])

/-- Fully split scalar CSR row 146699, above 994561. -/
theorem row_146699 : ordinaryPi (FullData.A.row (146699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 994561) := ⟨Elkies28.K28Z030.datum663.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146699 : Fin 149155) 994561
    Elkies28.K28Z030.datum663.translatedRoot Elkies28.K28Z030.datum664.translatedRoot Elkies28.K28Z030.datum665.translatedRoot
    Elkies28.K28Z030.datum663.exponent Elkies28.K28Z030.datum664.exponent Elkies28.K28Z030.datum665.exponent
    Elkies28.K28Z030.datum663.root Elkies28.K28Z030.datum664.root Elkies28.K28Z030.datum665.root
    78080 78081 78082
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum663 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum663 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum663 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum664 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum664 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum664 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum665 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum665 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum665 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78082, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146699) =
      [(78080, 2), (78081, 2), (78082, 2)])

/-- Fully split scalar CSR row 146700, above 994571. -/
theorem row_146700 : ordinaryPi (FullData.A.row (146700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 994571) := ⟨Elkies28.K28Z030.datum666.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146700 : Fin 149155) 994571
    Elkies28.K28Z030.datum666.translatedRoot Elkies28.K28Z030.datum667.translatedRoot Elkies28.K28Z030.datum668.translatedRoot
    Elkies28.K28Z030.datum666.exponent Elkies28.K28Z030.datum667.exponent Elkies28.K28Z030.datum668.exponent
    Elkies28.K28Z030.datum666.root Elkies28.K28Z030.datum667.root Elkies28.K28Z030.datum668.root
    78083 78084 78085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum666 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum666 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum666 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum667 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum667 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum667 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum668 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum668 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum668 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146700) =
      [(78083, 2), (78084, 2), (78085, 2)])

/-- Fully split scalar CSR row 146701, above 994813. -/
theorem row_146701 : ordinaryPi (FullData.A.row (146701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 994813) := ⟨Elkies28.K28Z030.datum680.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146701 : Fin 149155) 994813
    Elkies28.K28Z030.datum680.translatedRoot Elkies28.K28Z030.datum681.translatedRoot Elkies28.K28Z030.datum682.translatedRoot
    Elkies28.K28Z030.datum680.exponent Elkies28.K28Z030.datum681.exponent Elkies28.K28Z030.datum682.exponent
    Elkies28.K28Z030.datum680.root Elkies28.K28Z030.datum681.root Elkies28.K28Z030.datum682.root
    78097 78098 78099
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum680 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum680 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum680 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum681 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum681 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum681 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum682 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum682 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum682 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78099, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146701) =
      [(78097, 2), (78098, 2), (78099, 2)])

/-- Fully split scalar CSR row 146702, above 994871. -/
theorem row_146702 : ordinaryPi (FullData.A.row (146702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 994871) := ⟨Elkies28.K28Z030.datum686.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146702 : Fin 149155) 994871
    Elkies28.K28Z030.datum686.translatedRoot Elkies28.K28Z030.datum687.translatedRoot Elkies28.K28Z030.datum688.translatedRoot
    Elkies28.K28Z030.datum686.exponent Elkies28.K28Z030.datum687.exponent Elkies28.K28Z030.datum688.exponent
    Elkies28.K28Z030.datum686.root Elkies28.K28Z030.datum687.root Elkies28.K28Z030.datum688.root
    78103 78104 78105
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum686 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum686 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum686 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum687 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum687 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum687 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum688 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum688 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum688 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78105, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146702) =
      [(78103, 2), (78104, 2), (78105, 2)])

/-- Fully split scalar CSR row 146703, above 994949. -/
theorem row_146703 : ordinaryPi (FullData.A.row (146703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 994949) := ⟨Elkies28.K28Z030.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146703 : Fin 149155) 994949
    Elkies28.K28Z030.datum692.translatedRoot Elkies28.K28Z030.datum693.translatedRoot Elkies28.K28Z030.datum694.translatedRoot
    Elkies28.K28Z030.datum692.exponent Elkies28.K28Z030.datum693.exponent Elkies28.K28Z030.datum694.exponent
    Elkies28.K28Z030.datum692.root Elkies28.K28Z030.datum693.root Elkies28.K28Z030.datum694.root
    78109 78110 78111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum692 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum692 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum692 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum693 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum693 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum693 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum694 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum694 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum694 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146703) =
      [(78109, 2), (78110, 2), (78111, 2)])

/-- Fully split scalar CSR row 146704, above 995053. -/
theorem row_146704 : ordinaryPi (FullData.A.row (146704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 995053) := ⟨Elkies28.K28Z030.datum698.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146704 : Fin 149155) 995053
    Elkies28.K28Z030.datum698.translatedRoot Elkies28.K28Z030.datum699.translatedRoot Elkies28.K28Z030.datum700.translatedRoot
    Elkies28.K28Z030.datum698.exponent Elkies28.K28Z030.datum699.exponent Elkies28.K28Z030.datum700.exponent
    Elkies28.K28Z030.datum698.root Elkies28.K28Z030.datum699.root Elkies28.K28Z030.datum700.root
    78115 78116 78117
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum698 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum698 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum698 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum699 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum699 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum699 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum700 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum700 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum700 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78117, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146704) =
      [(78115, 2), (78116, 2), (78117, 2)])

/-- Fully split scalar CSR row 146705, above 995167. -/
theorem row_146705 : ordinaryPi (FullData.A.row (146705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 995167) := ⟨Elkies28.K28Z030.datum703.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146705 : Fin 149155) 995167
    Elkies28.K28Z030.datum703.translatedRoot Elkies28.K28Z030.datum704.translatedRoot Elkies28.K28Z030.datum705.translatedRoot
    Elkies28.K28Z030.datum703.exponent Elkies28.K28Z030.datum704.exponent Elkies28.K28Z030.datum705.exponent
    Elkies28.K28Z030.datum703.root Elkies28.K28Z030.datum704.root Elkies28.K28Z030.datum705.root
    78120 78121 78122
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum703 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum703 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum703 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum704 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum704 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum704 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum705 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum705 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum705 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78122, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146705) =
      [(78120, 2), (78121, 2), (78122, 2)])

/-- Fully split scalar CSR row 146706, above 995219. -/
theorem row_146706 : ordinaryPi (FullData.A.row (146706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 995219) := ⟨Elkies28.K28Z030.datum707.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146706 : Fin 149155) 995219
    Elkies28.K28Z030.datum707.translatedRoot Elkies28.K28Z030.datum708.translatedRoot Elkies28.K28Z030.datum709.translatedRoot
    Elkies28.K28Z030.datum707.exponent Elkies28.K28Z030.datum708.exponent Elkies28.K28Z030.datum709.exponent
    Elkies28.K28Z030.datum707.root Elkies28.K28Z030.datum708.root Elkies28.K28Z030.datum709.root
    78124 78125 78126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum707 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum707 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum707 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum708 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum708 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum708 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum709 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum709 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum709 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146706) =
      [(78124, 2), (78125, 2), (78126, 2)])

/-- Fully split scalar CSR row 146707, above 995341. -/
theorem row_146707 : ordinaryPi (FullData.A.row (146707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 995341) := ⟨Elkies28.K28Z030.datum716.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146707 : Fin 149155) 995341
    Elkies28.K28Z030.datum716.translatedRoot Elkies28.K28Z030.datum717.translatedRoot Elkies28.K28Z030.datum718.translatedRoot
    Elkies28.K28Z030.datum716.exponent Elkies28.K28Z030.datum717.exponent Elkies28.K28Z030.datum718.exponent
    Elkies28.K28Z030.datum716.root Elkies28.K28Z030.datum717.root Elkies28.K28Z030.datum718.root
    78133 78134 78135
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum716 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum716 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum716 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum717 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum717 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum717 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum718 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum718 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum718 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78135, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146707) =
      [(78133, 2), (78134, 2), (78135, 2)])

/-- Fully split scalar CSR row 146708, above 995431. -/
theorem row_146708 : ordinaryPi (FullData.A.row (146708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 995431) := ⟨Elkies28.K28Z030.datum723.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146708 : Fin 149155) 995431
    Elkies28.K28Z030.datum723.translatedRoot Elkies28.K28Z030.datum724.translatedRoot Elkies28.K28Z030.datum725.translatedRoot
    Elkies28.K28Z030.datum723.exponent Elkies28.K28Z030.datum724.exponent Elkies28.K28Z030.datum725.exponent
    Elkies28.K28Z030.datum723.root Elkies28.K28Z030.datum724.root Elkies28.K28Z030.datum725.root
    78140 78141 78142
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum723 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum723 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum723 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum724 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum724 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum724 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum725 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum725 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum725 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78142, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146708) =
      [(78140, 2), (78141, 2), (78142, 2)])

/-- Fully split scalar CSR row 146709, above 995531. -/
theorem row_146709 : ordinaryPi (FullData.A.row (146709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 995531) := ⟨Elkies28.K28Z030.datum729.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146709 : Fin 149155) 995531
    Elkies28.K28Z030.datum729.translatedRoot Elkies28.K28Z030.datum730.translatedRoot Elkies28.K28Z030.datum731.translatedRoot
    Elkies28.K28Z030.datum729.exponent Elkies28.K28Z030.datum730.exponent Elkies28.K28Z030.datum731.exponent
    Elkies28.K28Z030.datum729.root Elkies28.K28Z030.datum730.root Elkies28.K28Z030.datum731.root
    78146 78147 78148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum729 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum729 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum729 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum730 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum730 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum730 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum731 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum731 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum731 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146709) =
      [(78146, 2), (78147, 2), (78148, 2)])

/-- Fully split scalar CSR row 146710, above 995539. -/
theorem row_146710 : ordinaryPi (FullData.A.row (146710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 995539) := ⟨Elkies28.K28Z030.datum732.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146710 : Fin 149155) 995539
    Elkies28.K28Z030.datum732.translatedRoot Elkies28.K28Z030.datum733.translatedRoot Elkies28.K28Z030.datum734.translatedRoot
    Elkies28.K28Z030.datum732.exponent Elkies28.K28Z030.datum733.exponent Elkies28.K28Z030.datum734.exponent
    Elkies28.K28Z030.datum732.root Elkies28.K28Z030.datum733.root Elkies28.K28Z030.datum734.root
    78149 78150 78151
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum732 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum732 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum732 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum733 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum733 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum733 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum734 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum734 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum734 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78151, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146710) =
      [(78149, 2), (78150, 2), (78151, 2)])

/-- Fully split scalar CSR row 146711, above 995651. -/
theorem row_146711 : ordinaryPi (FullData.A.row (146711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 995651) := ⟨Elkies28.K28Z030.datum740.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146711 : Fin 149155) 995651
    Elkies28.K28Z030.datum740.translatedRoot Elkies28.K28Z030.datum741.translatedRoot Elkies28.K28Z030.datum742.translatedRoot
    Elkies28.K28Z030.datum740.exponent Elkies28.K28Z030.datum741.exponent Elkies28.K28Z030.datum742.exponent
    Elkies28.K28Z030.datum740.root Elkies28.K28Z030.datum741.root Elkies28.K28Z030.datum742.root
    78157 78158 78159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum740 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum740 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum740 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum741 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum741 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum741 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum742 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum742 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum742 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146711) =
      [(78157, 2), (78158, 2), (78159, 2)])

/-- Fully split scalar CSR row 146712, above 995669. -/
theorem row_146712 : ordinaryPi (FullData.A.row (146712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 995669) := ⟨Elkies28.K28Z030.datum744.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146712 : Fin 149155) 995669
    Elkies28.K28Z030.datum744.translatedRoot Elkies28.K28Z030.datum745.translatedRoot Elkies28.K28Z030.datum746.translatedRoot
    Elkies28.K28Z030.datum744.exponent Elkies28.K28Z030.datum745.exponent Elkies28.K28Z030.datum746.exponent
    Elkies28.K28Z030.datum744.root Elkies28.K28Z030.datum745.root Elkies28.K28Z030.datum746.root
    78161 78162 78163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum744 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum744 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum744 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum745 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum745 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum745 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum746 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum746 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum746 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146712) =
      [(78161, 2), (78162, 2), (78163, 2)])

/-- Fully split scalar CSR row 146713, above 995881. -/
theorem row_146713 : ordinaryPi (FullData.A.row (146713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 995881) := ⟨Elkies28.K28Z030.datum755.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146713 : Fin 149155) 995881
    Elkies28.K28Z030.datum755.translatedRoot Elkies28.K28Z030.datum756.translatedRoot Elkies28.K28Z030.datum757.translatedRoot
    Elkies28.K28Z030.datum755.exponent Elkies28.K28Z030.datum756.exponent Elkies28.K28Z030.datum757.exponent
    Elkies28.K28Z030.datum755.root Elkies28.K28Z030.datum756.root Elkies28.K28Z030.datum757.root
    78172 78173 78174
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum755 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum755 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum755 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum756 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum756 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum756 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum757 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum757 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum757 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78174, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146713) =
      [(78172, 2), (78173, 2), (78174, 2)])

/-- Fully split scalar CSR row 146714, above 995927. -/
theorem row_146714 : ordinaryPi (FullData.A.row (146714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 995927) := ⟨Elkies28.K28Z030.datum758.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146714 : Fin 149155) 995927
    Elkies28.K28Z030.datum758.translatedRoot Elkies28.K28Z030.datum759.translatedRoot Elkies28.K28Z030.datum760.translatedRoot
    Elkies28.K28Z030.datum758.exponent Elkies28.K28Z030.datum759.exponent Elkies28.K28Z030.datum760.exponent
    Elkies28.K28Z030.datum758.root Elkies28.K28Z030.datum759.root Elkies28.K28Z030.datum760.root
    78175 78176 78177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum758 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum758 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum758 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum759 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum759 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum759 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum760 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum760 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum760 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146714) =
      [(78175, 2), (78176, 2), (78177, 2)])

/-- Fully split scalar CSR row 146715, above 996173. -/
theorem row_146715 : ordinaryPi (FullData.A.row (146715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 996173) := ⟨Elkies28.K28Z030.datum773.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146715 : Fin 149155) 996173
    Elkies28.K28Z030.datum773.translatedRoot Elkies28.K28Z030.datum774.translatedRoot Elkies28.K28Z030.datum775.translatedRoot
    Elkies28.K28Z030.datum773.exponent Elkies28.K28Z030.datum774.exponent Elkies28.K28Z030.datum775.exponent
    Elkies28.K28Z030.datum773.root Elkies28.K28Z030.datum774.root Elkies28.K28Z030.datum775.root
    78190 78191 78192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum773 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum773 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum773 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum774 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum774 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum774 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum775 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum775 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum775 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146715) =
      [(78190, 2), (78191, 2), (78192, 2)])

/-- Fully split scalar CSR row 146716, above 996293. -/
theorem row_146716 : ordinaryPi (FullData.A.row (146716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 996293) := ⟨Elkies28.K28Z030.datum781.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146716 : Fin 149155) 996293
    Elkies28.K28Z030.datum781.translatedRoot Elkies28.K28Z030.datum782.translatedRoot Elkies28.K28Z030.datum783.translatedRoot
    Elkies28.K28Z030.datum781.exponent Elkies28.K28Z030.datum782.exponent Elkies28.K28Z030.datum783.exponent
    Elkies28.K28Z030.datum781.root Elkies28.K28Z030.datum782.root Elkies28.K28Z030.datum783.root
    78198 78199 78200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum781 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum781 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum781 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum782 ∈ Elkies28.K28C390.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum782 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum782 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum783 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum783 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum783 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146716) =
      [(78198, 2), (78199, 2), (78200, 2)])

/-- Fully split scalar CSR row 146717, above 996403. -/
theorem row_146717 : ordinaryPi (FullData.A.row (146717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 996403) := ⟨Elkies28.K28Z030.datum789.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146717 : Fin 149155) 996403
    Elkies28.K28Z030.datum789.translatedRoot Elkies28.K28Z030.datum790.translatedRoot Elkies28.K28Z030.datum791.translatedRoot
    Elkies28.K28Z030.datum789.exponent Elkies28.K28Z030.datum790.exponent Elkies28.K28Z030.datum791.exponent
    Elkies28.K28Z030.datum789.root Elkies28.K28Z030.datum790.root Elkies28.K28Z030.datum791.root
    78206 78207 78208
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum789 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum789 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum789 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum790 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum790 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum790 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum791 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum791 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum791 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78208, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146717) =
      [(78206, 2), (78207, 2), (78208, 2)])

/-- Fully split scalar CSR row 146718, above 996407. -/
theorem row_146718 : ordinaryPi (FullData.A.row (146718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 996407) := ⟨Elkies28.K28Z030.datum792.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146718 : Fin 149155) 996407
    Elkies28.K28Z030.datum792.translatedRoot Elkies28.K28Z030.datum793.translatedRoot Elkies28.K28Z030.datum794.translatedRoot
    Elkies28.K28Z030.datum792.exponent Elkies28.K28Z030.datum793.exponent Elkies28.K28Z030.datum794.exponent
    Elkies28.K28Z030.datum792.root Elkies28.K28Z030.datum793.root Elkies28.K28Z030.datum794.root
    78209 78210 78211
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum792 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum792 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum792 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum793 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum793 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum793 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum794 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum794 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum794 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78211, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146718) =
      [(78209, 2), (78210, 2), (78211, 2)])

/-- Fully split scalar CSR row 146719, above 996529. -/
theorem row_146719 : ordinaryPi (FullData.A.row (146719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 996529) := ⟨Elkies28.K28Z030.datum800.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146719 : Fin 149155) 996529
    Elkies28.K28Z030.datum800.translatedRoot Elkies28.K28Z030.datum801.translatedRoot Elkies28.K28Z030.datum802.translatedRoot
    Elkies28.K28Z030.datum800.exponent Elkies28.K28Z030.datum801.exponent Elkies28.K28Z030.datum802.exponent
    Elkies28.K28Z030.datum800.root Elkies28.K28Z030.datum801.root Elkies28.K28Z030.datum802.root
    78217 78218 78219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum800 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum800 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum800 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum801 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum801 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum801 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum802 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum802 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum802 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146719) =
      [(78217, 2), (78218, 2), (78219, 2)])

/-- Fully split scalar CSR row 146720, above 996617. -/
theorem row_146720 : ordinaryPi (FullData.A.row (146720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 996617) := ⟨Elkies28.K28Z030.datum805.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146720 : Fin 149155) 996617
    Elkies28.K28Z030.datum805.translatedRoot Elkies28.K28Z030.datum806.translatedRoot Elkies28.K28Z030.datum807.translatedRoot
    Elkies28.K28Z030.datum805.exponent Elkies28.K28Z030.datum806.exponent Elkies28.K28Z030.datum807.exponent
    Elkies28.K28Z030.datum805.root Elkies28.K28Z030.datum806.root Elkies28.K28Z030.datum807.root
    78222 78223 78224
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum805 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum805 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum805 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum806 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum806 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum806 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum807 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum807 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum807 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78224, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146720) =
      [(78222, 2), (78223, 2), (78224, 2)])

/-- Fully split scalar CSR row 146721, above 996899. -/
theorem row_146721 : ordinaryPi (FullData.A.row (146721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 996899) := ⟨Elkies28.K28Z030.datum819.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146721 : Fin 149155) 996899
    Elkies28.K28Z030.datum819.translatedRoot Elkies28.K28Z030.datum820.translatedRoot Elkies28.K28Z030.datum821.translatedRoot
    Elkies28.K28Z030.datum819.exponent Elkies28.K28Z030.datum820.exponent Elkies28.K28Z030.datum821.exponent
    Elkies28.K28Z030.datum819.root Elkies28.K28Z030.datum820.root Elkies28.K28Z030.datum821.root
    78236 78237 78238
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum819 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum819 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum819 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum820 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum820 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum820 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum821 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum821 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum821 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78238, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146721) =
      [(78236, 2), (78237, 2), (78238, 2)])

/-- Fully split scalar CSR row 146722, above 996953. -/
theorem row_146722 : ordinaryPi (FullData.A.row (146722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 996953) := ⟨Elkies28.K28Z030.datum822.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146722 : Fin 149155) 996953
    Elkies28.K28Z030.datum822.translatedRoot Elkies28.K28Z030.datum823.translatedRoot Elkies28.K28Z030.datum824.translatedRoot
    Elkies28.K28Z030.datum822.exponent Elkies28.K28Z030.datum823.exponent Elkies28.K28Z030.datum824.exponent
    Elkies28.K28Z030.datum822.root Elkies28.K28Z030.datum823.root Elkies28.K28Z030.datum824.root
    78239 78240 78241
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum822 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum822 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum822 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum823 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum823 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum823 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum824 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum824 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum824 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78241, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146722) =
      [(78239, 2), (78240, 2), (78241, 2)])

/-- Fully split scalar CSR row 146723, above 997013. -/
theorem row_146723 : ordinaryPi (FullData.A.row (146723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997013) := ⟨Elkies28.K28Z030.datum828.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146723 : Fin 149155) 997013
    Elkies28.K28Z030.datum828.translatedRoot Elkies28.K28Z030.datum829.translatedRoot Elkies28.K28Z030.datum830.translatedRoot
    Elkies28.K28Z030.datum828.exponent Elkies28.K28Z030.datum829.exponent Elkies28.K28Z030.datum830.exponent
    Elkies28.K28Z030.datum828.root Elkies28.K28Z030.datum829.root Elkies28.K28Z030.datum830.root
    78245 78246 78247
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum828 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum828 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum828 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum829 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum829 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum829 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum830 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum830 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum830 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78247, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146723) =
      [(78245, 2), (78246, 2), (78247, 2)])

/-- Fully split scalar CSR row 146724, above 997057. -/
theorem row_146724 : ordinaryPi (FullData.A.row (146724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997057) := ⟨Elkies28.K28Z030.datum832.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146724 : Fin 149155) 997057
    Elkies28.K28Z030.datum832.translatedRoot Elkies28.K28Z030.datum833.translatedRoot Elkies28.K28Z030.datum834.translatedRoot
    Elkies28.K28Z030.datum832.exponent Elkies28.K28Z030.datum833.exponent Elkies28.K28Z030.datum834.exponent
    Elkies28.K28Z030.datum832.root Elkies28.K28Z030.datum833.root Elkies28.K28Z030.datum834.root
    78249 78250 78251
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum832 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum832 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum832 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum833 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum833 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum833 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum834 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum834 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum834 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78251, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146724) =
      [(78249, 2), (78250, 2), (78251, 2)])

/-- Fully split scalar CSR row 146725, above 997069. -/
theorem row_146725 : ordinaryPi (FullData.A.row (146725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997069) := ⟨Elkies28.K28Z030.datum835.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146725 : Fin 149155) 997069
    Elkies28.K28Z030.datum835.translatedRoot Elkies28.K28Z030.datum836.translatedRoot Elkies28.K28Z030.datum837.translatedRoot
    Elkies28.K28Z030.datum835.exponent Elkies28.K28Z030.datum836.exponent Elkies28.K28Z030.datum837.exponent
    Elkies28.K28Z030.datum835.root Elkies28.K28Z030.datum836.root Elkies28.K28Z030.datum837.root
    78252 78253 78254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum835 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum835 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum835 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum836 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum836 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum836 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum837 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum837 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum837 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146725) =
      [(78252, 2), (78253, 2), (78254, 2)])

/-- Fully split scalar CSR row 146726, above 997121. -/
theorem row_146726 : ordinaryPi (FullData.A.row (146726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997121) := ⟨Elkies28.K28Z030.datum844.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146726 : Fin 149155) 997121
    Elkies28.K28Z030.datum844.translatedRoot Elkies28.K28Z030.datum845.translatedRoot Elkies28.K28Z030.datum846.translatedRoot
    Elkies28.K28Z030.datum844.exponent Elkies28.K28Z030.datum845.exponent Elkies28.K28Z030.datum846.exponent
    Elkies28.K28Z030.datum844.root Elkies28.K28Z030.datum845.root Elkies28.K28Z030.datum846.root
    78261 78262 78263
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum844 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum844 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum844 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum845 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum845 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum845 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum846 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum846 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum846 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78263, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146726) =
      [(78261, 2), (78262, 2), (78263, 2)])

/-- Fully split scalar CSR row 146727, above 997123. -/
theorem row_146727 : ordinaryPi (FullData.A.row (146727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997123) := ⟨Elkies28.K28Z030.datum847.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146727 : Fin 149155) 997123
    Elkies28.K28Z030.datum847.translatedRoot Elkies28.K28Z030.datum848.translatedRoot Elkies28.K28Z030.datum849.translatedRoot
    Elkies28.K28Z030.datum847.exponent Elkies28.K28Z030.datum848.exponent Elkies28.K28Z030.datum849.exponent
    Elkies28.K28Z030.datum847.root Elkies28.K28Z030.datum848.root Elkies28.K28Z030.datum849.root
    78264 78265 78266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum847 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum847 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum847 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum848 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum848 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum848 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum849 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum849 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum849 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146727) =
      [(78264, 2), (78265, 2), (78266, 2)])

/-- Fully split scalar CSR row 146728, above 997201. -/
theorem row_146728 : ordinaryPi (FullData.A.row (146728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997201) := ⟨Elkies28.K28Z030.datum854.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146728 : Fin 149155) 997201
    Elkies28.K28Z030.datum854.translatedRoot Elkies28.K28Z030.datum855.translatedRoot Elkies28.K28Z030.datum856.translatedRoot
    Elkies28.K28Z030.datum854.exponent Elkies28.K28Z030.datum855.exponent Elkies28.K28Z030.datum856.exponent
    Elkies28.K28Z030.datum854.root Elkies28.K28Z030.datum855.root Elkies28.K28Z030.datum856.root
    78271 78272 78273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum854 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum854 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum854 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum855 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum855 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum855 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum856 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum856 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum856 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146728) =
      [(78271, 2), (78272, 2), (78273, 2)])

/-- Fully split scalar CSR row 146729, above 997247. -/
theorem row_146729 : ordinaryPi (FullData.A.row (146729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997247) := ⟨Elkies28.K28Z030.datum859.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146729 : Fin 149155) 997247
    Elkies28.K28Z030.datum859.translatedRoot Elkies28.K28Z030.datum860.translatedRoot Elkies28.K28Z030.datum861.translatedRoot
    Elkies28.K28Z030.datum859.exponent Elkies28.K28Z030.datum860.exponent Elkies28.K28Z030.datum861.exponent
    Elkies28.K28Z030.datum859.root Elkies28.K28Z030.datum860.root Elkies28.K28Z030.datum861.root
    78276 78277 78278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum859 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum859 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum859 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum860 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum860 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum860 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum861 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum861 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum861 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146729) =
      [(78276, 2), (78277, 2), (78278, 2)])

/-- Fully split scalar CSR row 146730, above 997369. -/
theorem row_146730 : ordinaryPi (FullData.A.row (146730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997369) := ⟨Elkies28.K28Z030.datum870.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146730 : Fin 149155) 997369
    Elkies28.K28Z030.datum870.translatedRoot Elkies28.K28Z030.datum871.translatedRoot Elkies28.K28Z030.datum872.translatedRoot
    Elkies28.K28Z030.datum870.exponent Elkies28.K28Z030.datum871.exponent Elkies28.K28Z030.datum872.exponent
    Elkies28.K28Z030.datum870.root Elkies28.K28Z030.datum871.root Elkies28.K28Z030.datum872.root
    78287 78288 78289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum870 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum870 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum870 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum871 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum871 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum871 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum872 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum872 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum872 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146730) =
      [(78287, 2), (78288, 2), (78289, 2)])

/-- Fully split scalar CSR row 146731, above 997439. -/
theorem row_146731 : ordinaryPi (FullData.A.row (146731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997439) := ⟨Elkies28.K28Z030.datum875.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146731 : Fin 149155) 997439
    Elkies28.K28Z030.datum875.translatedRoot Elkies28.K28Z030.datum876.translatedRoot Elkies28.K28Z030.datum877.translatedRoot
    Elkies28.K28Z030.datum875.exponent Elkies28.K28Z030.datum876.exponent Elkies28.K28Z030.datum877.exponent
    Elkies28.K28Z030.datum875.root Elkies28.K28Z030.datum876.root Elkies28.K28Z030.datum877.root
    78292 78293 78294
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum875 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum875 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum875 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum876 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum876 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum876 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum877 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum877 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum877 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78294, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146731) =
      [(78292, 2), (78293, 2), (78294, 2)])

/-- Fully split scalar CSR row 146732, above 997511. -/
theorem row_146732 : ordinaryPi (FullData.A.row (146732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997511) := ⟨Elkies28.K28Z030.datum880.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146732 : Fin 149155) 997511
    Elkies28.K28Z030.datum880.translatedRoot Elkies28.K28Z030.datum881.translatedRoot Elkies28.K28Z030.datum882.translatedRoot
    Elkies28.K28Z030.datum880.exponent Elkies28.K28Z030.datum881.exponent Elkies28.K28Z030.datum882.exponent
    Elkies28.K28Z030.datum880.root Elkies28.K28Z030.datum881.root Elkies28.K28Z030.datum882.root
    78297 78298 78299
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum880 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum880 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum880 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum881 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum881 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum881 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum882 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum882 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum882 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78299, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146732) =
      [(78297, 2), (78298, 2), (78299, 2)])

/-- Fully split scalar CSR row 146733, above 997541. -/
theorem row_146733 : ordinaryPi (FullData.A.row (146733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997541) := ⟨Elkies28.K28Z030.datum883.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146733 : Fin 149155) 997541
    Elkies28.K28Z030.datum883.translatedRoot Elkies28.K28Z030.datum884.translatedRoot Elkies28.K28Z030.datum885.translatedRoot
    Elkies28.K28Z030.datum883.exponent Elkies28.K28Z030.datum884.exponent Elkies28.K28Z030.datum885.exponent
    Elkies28.K28Z030.datum883.root Elkies28.K28Z030.datum884.root Elkies28.K28Z030.datum885.root
    78300 78301 78302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum883 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum883 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum883 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum884 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum884 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum884 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum885 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum885 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum885 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146733) =
      [(78300, 2), (78301, 2), (78302, 2)])

/-- Fully split scalar CSR row 146734, above 997547. -/
theorem row_146734 : ordinaryPi (FullData.A.row (146734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997547) := ⟨Elkies28.K28Z030.datum886.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146734 : Fin 149155) 997547
    Elkies28.K28Z030.datum886.translatedRoot Elkies28.K28Z030.datum887.translatedRoot Elkies28.K28Z030.datum888.translatedRoot
    Elkies28.K28Z030.datum886.exponent Elkies28.K28Z030.datum887.exponent Elkies28.K28Z030.datum888.exponent
    Elkies28.K28Z030.datum886.root Elkies28.K28Z030.datum887.root Elkies28.K28Z030.datum888.root
    78303 78304 78305
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum886 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum886 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum886 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum887 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum887 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum887 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum888 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum888 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum888 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78305, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146734) =
      [(78303, 2), (78304, 2), (78305, 2)])

/-- Fully split scalar CSR row 146735, above 997727. -/
theorem row_146735 : ordinaryPi (FullData.A.row (146735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997727) := ⟨Elkies28.K28Z030.datum896.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146735 : Fin 149155) 997727
    Elkies28.K28Z030.datum896.translatedRoot Elkies28.K28Z030.datum897.translatedRoot Elkies28.K28Z030.datum898.translatedRoot
    Elkies28.K28Z030.datum896.exponent Elkies28.K28Z030.datum897.exponent Elkies28.K28Z030.datum898.exponent
    Elkies28.K28Z030.datum896.root Elkies28.K28Z030.datum897.root Elkies28.K28Z030.datum898.root
    78313 78314 78315
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum896 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum896 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum896 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum897 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum897 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum897 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum898 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum898 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum898 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78315, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146735) =
      [(78313, 2), (78314, 2), (78315, 2)])

/-- Fully split scalar CSR row 146736, above 997769. -/
theorem row_146736 : ordinaryPi (FullData.A.row (146736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997769) := ⟨Elkies28.K28Z030.datum900.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146736 : Fin 149155) 997769
    Elkies28.K28Z030.datum900.translatedRoot Elkies28.K28Z030.datum901.translatedRoot Elkies28.K28Z030.datum902.translatedRoot
    Elkies28.K28Z030.datum900.exponent Elkies28.K28Z030.datum901.exponent Elkies28.K28Z030.datum902.exponent
    Elkies28.K28Z030.datum900.root Elkies28.K28Z030.datum901.root Elkies28.K28Z030.datum902.root
    78317 78318 78319
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum900 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum900 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum900 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum901 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum901 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum901 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum902 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum902 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum902 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78319, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146736) =
      [(78317, 2), (78318, 2), (78319, 2)])

/-- Fully split scalar CSR row 146737, above 997807. -/
theorem row_146737 : ordinaryPi (FullData.A.row (146737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997807) := ⟨Elkies28.K28Z030.datum904.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146737 : Fin 149155) 997807
    Elkies28.K28Z030.datum904.translatedRoot Elkies28.K28Z030.datum905.translatedRoot Elkies28.K28Z030.datum906.translatedRoot
    Elkies28.K28Z030.datum904.exponent Elkies28.K28Z030.datum905.exponent Elkies28.K28Z030.datum906.exponent
    Elkies28.K28Z030.datum904.root Elkies28.K28Z030.datum905.root Elkies28.K28Z030.datum906.root
    78321 78322 78323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum904 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum904 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum904 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum905 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum905 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum905 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum906 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum906 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum906 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146737) =
      [(78321, 2), (78322, 2), (78323, 2)])

/-- Fully split scalar CSR row 146738, above 997933. -/
theorem row_146738 : ordinaryPi (FullData.A.row (146738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997933) := ⟨Elkies28.K28Z030.datum913.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146738 : Fin 149155) 997933
    Elkies28.K28Z030.datum913.translatedRoot Elkies28.K28Z030.datum914.translatedRoot Elkies28.K28Z030.datum915.translatedRoot
    Elkies28.K28Z030.datum913.exponent Elkies28.K28Z030.datum914.exponent Elkies28.K28Z030.datum915.exponent
    Elkies28.K28Z030.datum913.root Elkies28.K28Z030.datum914.root Elkies28.K28Z030.datum915.root
    78330 78331 78332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum913 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum913 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum913 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum914 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum914 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum914 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum915 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum915 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum915 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146738) =
      [(78330, 2), (78331, 2), (78332, 2)])

/-- Fully split scalar CSR row 146739, above 997991. -/
theorem row_146739 : ordinaryPi (FullData.A.row (146739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997991) := ⟨Elkies28.K28Z030.datum918.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146739 : Fin 149155) 997991
    Elkies28.K28Z030.datum918.translatedRoot Elkies28.K28Z030.datum919.translatedRoot Elkies28.K28Z030.datum920.translatedRoot
    Elkies28.K28Z030.datum918.exponent Elkies28.K28Z030.datum919.exponent Elkies28.K28Z030.datum920.exponent
    Elkies28.K28Z030.datum918.root Elkies28.K28Z030.datum919.root Elkies28.K28Z030.datum920.root
    78335 78336 78337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum918 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum918 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum918 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum919 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum919 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum919 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum920 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum920 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum920 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146739) =
      [(78335, 2), (78336, 2), (78337, 2)])

/-- Fully split scalar CSR row 146740, above 998161. -/
theorem row_146740 : ordinaryPi (FullData.A.row (146740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 998161) := ⟨Elkies28.K28Z030.datum926.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146740 : Fin 149155) 998161
    Elkies28.K28Z030.datum926.translatedRoot Elkies28.K28Z030.datum927.translatedRoot Elkies28.K28Z030.datum928.translatedRoot
    Elkies28.K28Z030.datum926.exponent Elkies28.K28Z030.datum927.exponent Elkies28.K28Z030.datum928.exponent
    Elkies28.K28Z030.datum926.root Elkies28.K28Z030.datum927.root Elkies28.K28Z030.datum928.root
    78343 78344 78345
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum926 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum926 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum926 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum927 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum927 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum927 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum928 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum928 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum928 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78345, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146740) =
      [(78343, 2), (78344, 2), (78345, 2)])

/-- Fully split scalar CSR row 146741, above 998213. -/
theorem row_146741 : ordinaryPi (FullData.A.row (146741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 998213) := ⟨Elkies28.K28Z030.datum930.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146741 : Fin 149155) 998213
    Elkies28.K28Z030.datum930.translatedRoot Elkies28.K28Z030.datum931.translatedRoot Elkies28.K28Z030.datum932.translatedRoot
    Elkies28.K28Z030.datum930.exponent Elkies28.K28Z030.datum931.exponent Elkies28.K28Z030.datum932.exponent
    Elkies28.K28Z030.datum930.root Elkies28.K28Z030.datum931.root Elkies28.K28Z030.datum932.root
    78347 78348 78349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum930 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum930 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum930 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum931 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum931 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum931 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum932 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum932 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum932 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146741) =
      [(78347, 2), (78348, 2), (78349, 2)])

/-- Fully split scalar CSR row 146742, above 998311. -/
theorem row_146742 : ordinaryPi (FullData.A.row (146742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 998311) := ⟨Elkies28.K28Z030.datum938.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146742 : Fin 149155) 998311
    Elkies28.K28Z030.datum938.translatedRoot Elkies28.K28Z030.datum939.translatedRoot Elkies28.K28Z030.datum940.translatedRoot
    Elkies28.K28Z030.datum938.exponent Elkies28.K28Z030.datum939.exponent Elkies28.K28Z030.datum940.exponent
    Elkies28.K28Z030.datum938.root Elkies28.K28Z030.datum939.root Elkies28.K28Z030.datum940.root
    78355 78356 78357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum938 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum938 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum938 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum939 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum939 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum939 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum940 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum940 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum940 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146742) =
      [(78355, 2), (78356, 2), (78357, 2)])

/-- Fully split scalar CSR row 146743, above 998329. -/
theorem row_146743 : ordinaryPi (FullData.A.row (146743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 998329) := ⟨Elkies28.K28Z030.datum941.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146743 : Fin 149155) 998329
    Elkies28.K28Z030.datum941.translatedRoot Elkies28.K28Z030.datum942.translatedRoot Elkies28.K28Z030.datum943.translatedRoot
    Elkies28.K28Z030.datum941.exponent Elkies28.K28Z030.datum942.exponent Elkies28.K28Z030.datum943.exponent
    Elkies28.K28Z030.datum941.root Elkies28.K28Z030.datum942.root Elkies28.K28Z030.datum943.root
    78358 78359 78360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum941 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum941 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum941 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum942 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum942 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum942 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum943 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum943 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum943 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146743) =
      [(78358, 2), (78359, 2), (78360, 2)])

/-- Fully split scalar CSR row 146744, above 998443. -/
theorem row_146744 : ordinaryPi (FullData.A.row (146744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 998443) := ⟨Elkies28.K28Z030.datum947.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146744 : Fin 149155) 998443
    Elkies28.K28Z030.datum947.translatedRoot Elkies28.K28Z030.datum948.translatedRoot Elkies28.K28Z030.datum949.translatedRoot
    Elkies28.K28Z030.datum947.exponent Elkies28.K28Z030.datum948.exponent Elkies28.K28Z030.datum949.exponent
    Elkies28.K28Z030.datum947.root Elkies28.K28Z030.datum948.root Elkies28.K28Z030.datum949.root
    78364 78365 78366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum947 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum947 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum947 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum948 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum948 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum948 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum949 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum949 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum949 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146744) =
      [(78364, 2), (78365, 2), (78366, 2)])

/-- Fully split scalar CSR row 146745, above 998497. -/
theorem row_146745 : ordinaryPi (FullData.A.row (146745 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 998497) := ⟨Elkies28.K28Z030.datum951.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146745 : Fin 149155) 998497
    Elkies28.K28Z030.datum951.translatedRoot Elkies28.K28Z030.datum952.translatedRoot Elkies28.K28Z030.datum953.translatedRoot
    Elkies28.K28Z030.datum951.exponent Elkies28.K28Z030.datum952.exponent Elkies28.K28Z030.datum953.exponent
    Elkies28.K28Z030.datum951.root Elkies28.K28Z030.datum952.root Elkies28.K28Z030.datum953.root
    78368 78369 78370
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum951 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum951 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum951 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum952 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum952 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum952 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum953 ∈ Elkies28.K28C391.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum953 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum953 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78370, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146745) =
      [(78368, 2), (78369, 2), (78370, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
