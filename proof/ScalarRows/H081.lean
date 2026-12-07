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
/-- Fully split scalar CSR row 141746, above 592289. -/
theorem row_141746 : ordinaryPi (FullData.A.row (141746 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 592289) := ⟨Elkies28.K28Z001.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141746 : Fin 149155) 592289
    Elkies28.K28Z001.datum056.translatedRoot Elkies28.K28Z001.datum057.translatedRoot Elkies28.K28Z001.datum058.translatedRoot
    Elkies28.K28Z001.datum056.exponent Elkies28.K28Z001.datum057.exponent Elkies28.K28Z001.datum058.exponent
    Elkies28.K28Z001.datum056.root Elkies28.K28Z001.datum057.root Elkies28.K28Z001.datum058.root
    48473 48474 48475
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum056 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum056 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum056 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum057 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum057 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum057 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum058 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum058 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum058 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48475, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141746) =
      [(48473, 2), (48474, 2), (48475, 2)])

/-- Fully split scalar CSR row 141747, above 592387. -/
theorem row_141747 : ordinaryPi (FullData.A.row (141747 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 592387) := ⟨Elkies28.K28Z001.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141747 : Fin 149155) 592387
    Elkies28.K28Z001.datum066.translatedRoot Elkies28.K28Z001.datum067.translatedRoot Elkies28.K28Z001.datum068.translatedRoot
    Elkies28.K28Z001.datum066.exponent Elkies28.K28Z001.datum067.exponent Elkies28.K28Z001.datum068.exponent
    Elkies28.K28Z001.datum066.root Elkies28.K28Z001.datum067.root Elkies28.K28Z001.datum068.root
    48483 48484 48485
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum066 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum066 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum066 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum067 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum067 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum068 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum068 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48485, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141747) =
      [(48483, 2), (48484, 2), (48485, 2)])

/-- Fully split scalar CSR row 141748, above 592429. -/
theorem row_141748 : ordinaryPi (FullData.A.row (141748 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 592429) := ⟨Elkies28.K28Z001.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141748 : Fin 149155) 592429
    Elkies28.K28Z001.datum070.translatedRoot Elkies28.K28Z001.datum071.translatedRoot Elkies28.K28Z001.datum072.translatedRoot
    Elkies28.K28Z001.datum070.exponent Elkies28.K28Z001.datum071.exponent Elkies28.K28Z001.datum072.exponent
    Elkies28.K28Z001.datum070.root Elkies28.K28Z001.datum071.root Elkies28.K28Z001.datum072.root
    48487 48488 48489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum070 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum070 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum070 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum071 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum071 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum071 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum072 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum072 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum072 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141748) =
      [(48487, 2), (48488, 2), (48489, 2)])

/-- Fully split scalar CSR row 141749, above 592507. -/
theorem row_141749 : ordinaryPi (FullData.A.row (141749 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 592507) := ⟨Elkies28.K28Z001.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141749 : Fin 149155) 592507
    Elkies28.K28Z001.datum077.translatedRoot Elkies28.K28Z001.datum078.translatedRoot Elkies28.K28Z001.datum079.translatedRoot
    Elkies28.K28Z001.datum077.exponent Elkies28.K28Z001.datum078.exponent Elkies28.K28Z001.datum079.exponent
    Elkies28.K28Z001.datum077.root Elkies28.K28Z001.datum078.root Elkies28.K28Z001.datum079.root
    48494 48495 48496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum077 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum077 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum077 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum078 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum078 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum078 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum079 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum079 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum079 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141749) =
      [(48494, 2), (48495, 2), (48496, 2)])

/-- Fully split scalar CSR row 141750, above 592621. -/
theorem row_141750 : ordinaryPi (FullData.A.row (141750 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 592621) := ⟨Elkies28.K28Z001.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141750 : Fin 149155) 592621
    Elkies28.K28Z001.datum085.translatedRoot Elkies28.K28Z001.datum086.translatedRoot Elkies28.K28Z001.datum087.translatedRoot
    Elkies28.K28Z001.datum085.exponent Elkies28.K28Z001.datum086.exponent Elkies28.K28Z001.datum087.exponent
    Elkies28.K28Z001.datum085.root Elkies28.K28Z001.datum086.root Elkies28.K28Z001.datum087.root
    48502 48503 48504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum085 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum085 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum086 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum086 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum086 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum087 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum087 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum087 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141750) =
      [(48502, 2), (48503, 2), (48504, 2)])

/-- Fully split scalar CSR row 141751, above 592663. -/
theorem row_141751 : ordinaryPi (FullData.A.row (141751 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 592663) := ⟨Elkies28.K28Z001.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141751 : Fin 149155) 592663
    Elkies28.K28Z001.datum090.translatedRoot Elkies28.K28Z001.datum091.translatedRoot Elkies28.K28Z001.datum092.translatedRoot
    Elkies28.K28Z001.datum090.exponent Elkies28.K28Z001.datum091.exponent Elkies28.K28Z001.datum092.exponent
    Elkies28.K28Z001.datum090.root Elkies28.K28Z001.datum091.root Elkies28.K28Z001.datum092.root
    48507 48508 48509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum090 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum090 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum090 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum091 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum091 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum092 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum092 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141751) =
      [(48507, 2), (48508, 2), (48509, 2)])

/-- Fully split scalar CSR row 141752, above 592723. -/
theorem row_141752 : ordinaryPi (FullData.A.row (141752 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 592723) := ⟨Elkies28.K28Z001.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141752 : Fin 149155) 592723
    Elkies28.K28Z001.datum094.translatedRoot Elkies28.K28Z001.datum095.translatedRoot Elkies28.K28Z001.datum096.translatedRoot
    Elkies28.K28Z001.datum094.exponent Elkies28.K28Z001.datum095.exponent Elkies28.K28Z001.datum096.exponent
    Elkies28.K28Z001.datum094.root Elkies28.K28Z001.datum095.root Elkies28.K28Z001.datum096.root
    48511 48512 48513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum094 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum094 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum094 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum095 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum095 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum095 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum096 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum096 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum096 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141752) =
      [(48511, 2), (48512, 2), (48513, 2)])

/-- Fully split scalar CSR row 141753, above 592759. -/
theorem row_141753 : ordinaryPi (FullData.A.row (141753 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 592759) := ⟨Elkies28.K28Z001.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141753 : Fin 149155) 592759
    Elkies28.K28Z001.datum100.translatedRoot Elkies28.K28Z001.datum101.translatedRoot Elkies28.K28Z001.datum102.translatedRoot
    Elkies28.K28Z001.datum100.exponent Elkies28.K28Z001.datum101.exponent Elkies28.K28Z001.datum102.exponent
    Elkies28.K28Z001.datum100.root Elkies28.K28Z001.datum101.root Elkies28.K28Z001.datum102.root
    48517 48518 48519
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum100 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum100 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum100 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum101 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum101 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum101 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum102 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum102 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum102 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48519, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141753) =
      [(48517, 2), (48518, 2), (48519, 2)])

/-- Fully split scalar CSR row 141754, above 592793. -/
theorem row_141754 : ordinaryPi (FullData.A.row (141754 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 592793) := ⟨Elkies28.K28Z001.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141754 : Fin 149155) 592793
    Elkies28.K28Z001.datum103.translatedRoot Elkies28.K28Z001.datum104.translatedRoot Elkies28.K28Z001.datum105.translatedRoot
    Elkies28.K28Z001.datum103.exponent Elkies28.K28Z001.datum104.exponent Elkies28.K28Z001.datum105.exponent
    Elkies28.K28Z001.datum103.root Elkies28.K28Z001.datum104.root Elkies28.K28Z001.datum105.root
    48520 48521 48522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum103 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum103 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum103 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum104 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum104 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum104 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum105 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum105 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum105 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141754) =
      [(48520, 2), (48521, 2), (48522, 2)])

/-- Fully split scalar CSR row 141755, above 592873. -/
theorem row_141755 : ordinaryPi (FullData.A.row (141755 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 592873) := ⟨Elkies28.K28Z001.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141755 : Fin 149155) 592873
    Elkies28.K28Z001.datum109.translatedRoot Elkies28.K28Z001.datum110.translatedRoot Elkies28.K28Z001.datum111.translatedRoot
    Elkies28.K28Z001.datum109.exponent Elkies28.K28Z001.datum110.exponent Elkies28.K28Z001.datum111.exponent
    Elkies28.K28Z001.datum109.root Elkies28.K28Z001.datum110.root Elkies28.K28Z001.datum111.root
    48526 48527 48528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum109 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum109 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum109 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum110 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum110 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum110 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum111 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum111 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum111 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141755) =
      [(48526, 2), (48527, 2), (48528, 2)])

/-- Fully split scalar CSR row 141756, above 593029. -/
theorem row_141756 : ordinaryPi (FullData.A.row (141756 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 593029) := ⟨Elkies28.K28Z001.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141756 : Fin 149155) 593029
    Elkies28.K28Z001.datum118.translatedRoot Elkies28.K28Z001.datum119.translatedRoot Elkies28.K28Z001.datum120.translatedRoot
    Elkies28.K28Z001.datum118.exponent Elkies28.K28Z001.datum119.exponent Elkies28.K28Z001.datum120.exponent
    Elkies28.K28Z001.datum118.root Elkies28.K28Z001.datum119.root Elkies28.K28Z001.datum120.root
    48535 48536 48537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum118 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum118 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum118 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum119 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum119 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum119 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum120 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum120 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141756) =
      [(48535, 2), (48536, 2), (48537, 2)])

/-- Fully split scalar CSR row 141757, above 593051. -/
theorem row_141757 : ordinaryPi (FullData.A.row (141757 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 593051) := ⟨Elkies28.K28Z001.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141757 : Fin 149155) 593051
    Elkies28.K28Z001.datum122.translatedRoot Elkies28.K28Z001.datum123.translatedRoot Elkies28.K28Z001.datum124.translatedRoot
    Elkies28.K28Z001.datum122.exponent Elkies28.K28Z001.datum123.exponent Elkies28.K28Z001.datum124.exponent
    Elkies28.K28Z001.datum122.root Elkies28.K28Z001.datum123.root Elkies28.K28Z001.datum124.root
    48539 48540 48541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum122 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum122 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum122 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum123 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum123 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum123 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum124 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum124 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum124 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141757) =
      [(48539, 2), (48540, 2), (48541, 2)])

/-- Fully split scalar CSR row 141758, above 593141. -/
theorem row_141758 : ordinaryPi (FullData.A.row (141758 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 593141) := ⟨Elkies28.K28Z001.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141758 : Fin 149155) 593141
    Elkies28.K28Z001.datum129.translatedRoot Elkies28.K28Z001.datum130.translatedRoot Elkies28.K28Z001.datum131.translatedRoot
    Elkies28.K28Z001.datum129.exponent Elkies28.K28Z001.datum130.exponent Elkies28.K28Z001.datum131.exponent
    Elkies28.K28Z001.datum129.root Elkies28.K28Z001.datum130.root Elkies28.K28Z001.datum131.root
    48546 48547 48548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum129 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum129 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum129 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum130 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum130 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum131 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum131 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141758) =
      [(48546, 2), (48547, 2), (48548, 2)])

/-- Fully split scalar CSR row 141759, above 593261. -/
theorem row_141759 : ordinaryPi (FullData.A.row (141759 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 593261) := ⟨Elkies28.K28Z001.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141759 : Fin 149155) 593261
    Elkies28.K28Z001.datum142.translatedRoot Elkies28.K28Z001.datum143.translatedRoot Elkies28.K28Z001.datum144.translatedRoot
    Elkies28.K28Z001.datum142.exponent Elkies28.K28Z001.datum143.exponent Elkies28.K28Z001.datum144.exponent
    Elkies28.K28Z001.datum142.root Elkies28.K28Z001.datum143.root Elkies28.K28Z001.datum144.root
    48559 48560 48561
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum142 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum142 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum142 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum143 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum143 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum143 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum144 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum144 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum144 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48561, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141759) =
      [(48559, 2), (48560, 2), (48561, 2)])

/-- Fully split scalar CSR row 141760, above 593387. -/
theorem row_141760 : ordinaryPi (FullData.A.row (141760 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 593387) := ⟨Elkies28.K28Z001.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141760 : Fin 149155) 593387
    Elkies28.K28Z001.datum150.translatedRoot Elkies28.K28Z001.datum151.translatedRoot Elkies28.K28Z001.datum152.translatedRoot
    Elkies28.K28Z001.datum150.exponent Elkies28.K28Z001.datum151.exponent Elkies28.K28Z001.datum152.exponent
    Elkies28.K28Z001.datum150.root Elkies28.K28Z001.datum151.root Elkies28.K28Z001.datum152.root
    48567 48568 48569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum150 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum150 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum150 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum151 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum151 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum151 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum152 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum152 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum152 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141760) =
      [(48567, 2), (48568, 2), (48569, 2)])

/-- Fully split scalar CSR row 141761, above 593473. -/
theorem row_141761 : ordinaryPi (FullData.A.row (141761 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 593473) := ⟨Elkies28.K28Z001.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141761 : Fin 149155) 593473
    Elkies28.K28Z001.datum156.translatedRoot Elkies28.K28Z001.datum157.translatedRoot Elkies28.K28Z001.datum158.translatedRoot
    Elkies28.K28Z001.datum156.exponent Elkies28.K28Z001.datum157.exponent Elkies28.K28Z001.datum158.exponent
    Elkies28.K28Z001.datum156.root Elkies28.K28Z001.datum157.root Elkies28.K28Z001.datum158.root
    48573 48574 48575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum156 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum156 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum156 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum157 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum157 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum157 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum158 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum158 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum158 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141761) =
      [(48573, 2), (48574, 2), (48575, 2)])

/-- Fully split scalar CSR row 141762, above 593491. -/
theorem row_141762 : ordinaryPi (FullData.A.row (141762 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 593491) := ⟨Elkies28.K28Z001.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141762 : Fin 149155) 593491
    Elkies28.K28Z001.datum159.translatedRoot Elkies28.K28Z001.datum160.translatedRoot Elkies28.K28Z001.datum161.translatedRoot
    Elkies28.K28Z001.datum159.exponent Elkies28.K28Z001.datum160.exponent Elkies28.K28Z001.datum161.exponent
    Elkies28.K28Z001.datum159.root Elkies28.K28Z001.datum160.root Elkies28.K28Z001.datum161.root
    48576 48577 48578
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum159 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum159 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum159 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum160 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum160 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum161 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum161 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48578, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141762) =
      [(48576, 2), (48577, 2), (48578, 2)])

/-- Fully split scalar CSR row 141763, above 593519. -/
theorem row_141763 : ordinaryPi (FullData.A.row (141763 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 593519) := ⟨Elkies28.K28Z001.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141763 : Fin 149155) 593519
    Elkies28.K28Z001.datum164.translatedRoot Elkies28.K28Z001.datum165.translatedRoot Elkies28.K28Z001.datum166.translatedRoot
    Elkies28.K28Z001.datum164.exponent Elkies28.K28Z001.datum165.exponent Elkies28.K28Z001.datum166.exponent
    Elkies28.K28Z001.datum164.root Elkies28.K28Z001.datum165.root Elkies28.K28Z001.datum166.root
    48581 48582 48583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum164 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum164 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum164 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum165 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum165 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum165 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum166 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum166 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum166 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141763) =
      [(48581, 2), (48582, 2), (48583, 2)])

/-- Fully split scalar CSR row 141764, above 593573. -/
theorem row_141764 : ordinaryPi (FullData.A.row (141764 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 593573) := ⟨Elkies28.K28Z001.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141764 : Fin 149155) 593573
    Elkies28.K28Z001.datum167.translatedRoot Elkies28.K28Z001.datum168.translatedRoot Elkies28.K28Z001.datum169.translatedRoot
    Elkies28.K28Z001.datum167.exponent Elkies28.K28Z001.datum168.exponent Elkies28.K28Z001.datum169.exponent
    Elkies28.K28Z001.datum167.root Elkies28.K28Z001.datum168.root Elkies28.K28Z001.datum169.root
    48584 48585 48586
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum167 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum167 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum167 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum168 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum168 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum168 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum169 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum169 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum169 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48586, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141764) =
      [(48584, 2), (48585, 2), (48586, 2)])

/-- Fully split scalar CSR row 141765, above 593851. -/
theorem row_141765 : ordinaryPi (FullData.A.row (141765 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 593851) := ⟨Elkies28.K28Z001.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141765 : Fin 149155) 593851
    Elkies28.K28Z001.datum175.translatedRoot Elkies28.K28Z001.datum176.translatedRoot Elkies28.K28Z001.datum177.translatedRoot
    Elkies28.K28Z001.datum175.exponent Elkies28.K28Z001.datum176.exponent Elkies28.K28Z001.datum177.exponent
    Elkies28.K28Z001.datum175.root Elkies28.K28Z001.datum176.root Elkies28.K28Z001.datum177.root
    48592 48593 48594
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum175 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum175 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum175 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum176 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum176 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum176 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum177 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum177 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum177 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48594, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141765) =
      [(48592, 2), (48593, 2), (48594, 2)])

/-- Fully split scalar CSR row 141766, above 593933. -/
theorem row_141766 : ordinaryPi (FullData.A.row (141766 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 593933) := ⟨Elkies28.K28Z001.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141766 : Fin 149155) 593933
    Elkies28.K28Z001.datum179.translatedRoot Elkies28.K28Z001.datum180.translatedRoot Elkies28.K28Z001.datum181.translatedRoot
    Elkies28.K28Z001.datum179.exponent Elkies28.K28Z001.datum180.exponent Elkies28.K28Z001.datum181.exponent
    Elkies28.K28Z001.datum179.root Elkies28.K28Z001.datum180.root Elkies28.K28Z001.datum181.root
    48596 48597 48598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum179 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum179 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum180 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum180 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum180 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum181 ∈ Elkies28.K28C242.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum181 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum181 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141766) =
      [(48596, 2), (48597, 2), (48598, 2)])

/-- Fully split scalar CSR row 141767, above 594203. -/
theorem row_141767 : ordinaryPi (FullData.A.row (141767 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 594203) := ⟨Elkies28.K28Z001.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141767 : Fin 149155) 594203
    Elkies28.K28Z001.datum196.translatedRoot Elkies28.K28Z001.datum197.translatedRoot Elkies28.K28Z001.datum198.translatedRoot
    Elkies28.K28Z001.datum196.exponent Elkies28.K28Z001.datum197.exponent Elkies28.K28Z001.datum198.exponent
    Elkies28.K28Z001.datum196.root Elkies28.K28Z001.datum197.root Elkies28.K28Z001.datum198.root
    48613 48614 48615
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum196 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum196 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum197 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum197 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum197 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum198 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum198 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum198 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48615, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141767) =
      [(48613, 2), (48614, 2), (48615, 2)])

/-- Fully split scalar CSR row 141768, above 594281. -/
theorem row_141768 : ordinaryPi (FullData.A.row (141768 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 594281) := ⟨Elkies28.K28Z001.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141768 : Fin 149155) 594281
    Elkies28.K28Z001.datum202.translatedRoot Elkies28.K28Z001.datum203.translatedRoot Elkies28.K28Z001.datum204.translatedRoot
    Elkies28.K28Z001.datum202.exponent Elkies28.K28Z001.datum203.exponent Elkies28.K28Z001.datum204.exponent
    Elkies28.K28Z001.datum202.root Elkies28.K28Z001.datum203.root Elkies28.K28Z001.datum204.root
    48619 48620 48621
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum202 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum202 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum203 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum203 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum204 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum204 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48621, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141768) =
      [(48619, 2), (48620, 2), (48621, 2)])

/-- Fully split scalar CSR row 141769, above 594283. -/
theorem row_141769 : ordinaryPi (FullData.A.row (141769 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 594283) := ⟨Elkies28.K28Z001.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141769 : Fin 149155) 594283
    Elkies28.K28Z001.datum205.translatedRoot Elkies28.K28Z001.datum206.translatedRoot Elkies28.K28Z001.datum207.translatedRoot
    Elkies28.K28Z001.datum205.exponent Elkies28.K28Z001.datum206.exponent Elkies28.K28Z001.datum207.exponent
    Elkies28.K28Z001.datum205.root Elkies28.K28Z001.datum206.root Elkies28.K28Z001.datum207.root
    48622 48623 48624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum205 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum205 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum205 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum206 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum206 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum206 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum207 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum207 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141769) =
      [(48622, 2), (48623, 2), (48624, 2)])

/-- Fully split scalar CSR row 141770, above 594313. -/
theorem row_141770 : ordinaryPi (FullData.A.row (141770 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 594313) := ⟨Elkies28.K28Z001.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141770 : Fin 149155) 594313
    Elkies28.K28Z001.datum209.translatedRoot Elkies28.K28Z001.datum210.translatedRoot Elkies28.K28Z001.datum211.translatedRoot
    Elkies28.K28Z001.datum209.exponent Elkies28.K28Z001.datum210.exponent Elkies28.K28Z001.datum211.exponent
    Elkies28.K28Z001.datum209.root Elkies28.K28Z001.datum210.root Elkies28.K28Z001.datum211.root
    48626 48627 48628
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum209 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum209 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum210 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum210 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum210 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum211 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum211 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum211 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48628, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141770) =
      [(48626, 2), (48627, 2), (48628, 2)])

/-- Fully split scalar CSR row 141771, above 594533. -/
theorem row_141771 : ordinaryPi (FullData.A.row (141771 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 594533) := ⟨Elkies28.K28Z001.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141771 : Fin 149155) 594533
    Elkies28.K28Z001.datum223.translatedRoot Elkies28.K28Z001.datum224.translatedRoot Elkies28.K28Z001.datum225.translatedRoot
    Elkies28.K28Z001.datum223.exponent Elkies28.K28Z001.datum224.exponent Elkies28.K28Z001.datum225.exponent
    Elkies28.K28Z001.datum223.root Elkies28.K28Z001.datum224.root Elkies28.K28Z001.datum225.root
    48640 48641 48642
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum223 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum223 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum223 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum224 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum224 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum224 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum225 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum225 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48642, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141771) =
      [(48640, 2), (48641, 2), (48642, 2)])

/-- Fully split scalar CSR row 141772, above 594551. -/
theorem row_141772 : ordinaryPi (FullData.A.row (141772 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 594551) := ⟨Elkies28.K28Z001.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141772 : Fin 149155) 594551
    Elkies28.K28Z001.datum226.translatedRoot Elkies28.K28Z001.datum227.translatedRoot Elkies28.K28Z001.datum228.translatedRoot
    Elkies28.K28Z001.datum226.exponent Elkies28.K28Z001.datum227.exponent Elkies28.K28Z001.datum228.exponent
    Elkies28.K28Z001.datum226.root Elkies28.K28Z001.datum227.root Elkies28.K28Z001.datum228.root
    48643 48644 48645
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum226 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum226 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum226 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum227 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum227 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum227 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum228 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum228 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum228 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48645, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141772) =
      [(48643, 2), (48644, 2), (48645, 2)])

/-- Fully split scalar CSR row 141773, above 594889. -/
theorem row_141773 : ordinaryPi (FullData.A.row (141773 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 594889) := ⟨Elkies28.K28Z001.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141773 : Fin 149155) 594889
    Elkies28.K28Z001.datum245.translatedRoot Elkies28.K28Z001.datum246.translatedRoot Elkies28.K28Z001.datum247.translatedRoot
    Elkies28.K28Z001.datum245.exponent Elkies28.K28Z001.datum246.exponent Elkies28.K28Z001.datum247.exponent
    Elkies28.K28Z001.datum245.root Elkies28.K28Z001.datum246.root Elkies28.K28Z001.datum247.root
    48662 48663 48664
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum245 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum245 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum245 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum246 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum246 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum246 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum247 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum247 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48664, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141773) =
      [(48662, 2), (48663, 2), (48664, 2)])

/-- Fully split scalar CSR row 141774, above 594899. -/
theorem row_141774 : ordinaryPi (FullData.A.row (141774 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 594899) := ⟨Elkies28.K28Z001.datum248.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141774 : Fin 149155) 594899
    Elkies28.K28Z001.datum248.translatedRoot Elkies28.K28Z001.datum249.translatedRoot Elkies28.K28Z001.datum250.translatedRoot
    Elkies28.K28Z001.datum248.exponent Elkies28.K28Z001.datum249.exponent Elkies28.K28Z001.datum250.exponent
    Elkies28.K28Z001.datum248.root Elkies28.K28Z001.datum249.root Elkies28.K28Z001.datum250.root
    48665 48666 48667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum248 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum248 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum248 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum249 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum249 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum249 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum250 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum250 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum250 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141774) =
      [(48665, 2), (48666, 2), (48667, 2)])

/-- Fully split scalar CSR row 141775, above 594929. -/
theorem row_141775 : ordinaryPi (FullData.A.row (141775 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 594929) := ⟨Elkies28.K28Z001.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141775 : Fin 149155) 594929
    Elkies28.K28Z001.datum252.translatedRoot Elkies28.K28Z001.datum253.translatedRoot Elkies28.K28Z001.datum254.translatedRoot
    Elkies28.K28Z001.datum252.exponent Elkies28.K28Z001.datum253.exponent Elkies28.K28Z001.datum254.exponent
    Elkies28.K28Z001.datum252.root Elkies28.K28Z001.datum253.root Elkies28.K28Z001.datum254.root
    48669 48670 48671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum252 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum252 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum252 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum253 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum253 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum253 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum254 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum254 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141775) =
      [(48669, 2), (48670, 2), (48671, 2)])

/-- Fully split scalar CSR row 141776, above 594989. -/
theorem row_141776 : ordinaryPi (FullData.A.row (141776 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 594989) := ⟨Elkies28.K28Z001.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141776 : Fin 149155) 594989
    Elkies28.K28Z001.datum256.translatedRoot Elkies28.K28Z001.datum257.translatedRoot Elkies28.K28Z001.datum258.translatedRoot
    Elkies28.K28Z001.datum256.exponent Elkies28.K28Z001.datum257.exponent Elkies28.K28Z001.datum258.exponent
    Elkies28.K28Z001.datum256.root Elkies28.K28Z001.datum257.root Elkies28.K28Z001.datum258.root
    48673 48674 48675
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum256 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum256 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum256 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum257 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum257 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum257 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum258 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum258 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum258 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48675, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141776) =
      [(48673, 2), (48674, 2), (48675, 2)])

/-- Fully split scalar CSR row 141777, above 595043. -/
theorem row_141777 : ordinaryPi (FullData.A.row (141777 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 595043) := ⟨Elkies28.K28Z001.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141777 : Fin 149155) 595043
    Elkies28.K28Z001.datum261.translatedRoot Elkies28.K28Z001.datum262.translatedRoot Elkies28.K28Z001.datum263.translatedRoot
    Elkies28.K28Z001.datum261.exponent Elkies28.K28Z001.datum262.exponent Elkies28.K28Z001.datum263.exponent
    Elkies28.K28Z001.datum261.root Elkies28.K28Z001.datum262.root Elkies28.K28Z001.datum263.root
    48678 48679 48680
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum261 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum261 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum261 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum262 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum262 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum262 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum263 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum263 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum263 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48680, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141777) =
      [(48678, 2), (48679, 2), (48680, 2)])

/-- Fully split scalar CSR row 141778, above 595081. -/
theorem row_141778 : ordinaryPi (FullData.A.row (141778 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 595081) := ⟨Elkies28.K28Z001.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141778 : Fin 149155) 595081
    Elkies28.K28Z001.datum266.translatedRoot Elkies28.K28Z001.datum267.translatedRoot Elkies28.K28Z001.datum268.translatedRoot
    Elkies28.K28Z001.datum266.exponent Elkies28.K28Z001.datum267.exponent Elkies28.K28Z001.datum268.exponent
    Elkies28.K28Z001.datum266.root Elkies28.K28Z001.datum267.root Elkies28.K28Z001.datum268.root
    48683 48684 48685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum266 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum266 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum266 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum267 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum267 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum267 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum268 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum268 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum268 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141778) =
      [(48683, 2), (48684, 2), (48685, 2)])

/-- Fully split scalar CSR row 141779, above 595123. -/
theorem row_141779 : ordinaryPi (FullData.A.row (141779 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 595123) := ⟨Elkies28.K28Z001.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141779 : Fin 149155) 595123
    Elkies28.K28Z001.datum271.translatedRoot Elkies28.K28Z001.datum272.translatedRoot Elkies28.K28Z001.datum273.translatedRoot
    Elkies28.K28Z001.datum271.exponent Elkies28.K28Z001.datum272.exponent Elkies28.K28Z001.datum273.exponent
    Elkies28.K28Z001.datum271.root Elkies28.K28Z001.datum272.root Elkies28.K28Z001.datum273.root
    48688 48689 48690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum271 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum271 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum271 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum272 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum272 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum272 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum273 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum273 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum273 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141779) =
      [(48688, 2), (48689, 2), (48690, 2)])

/-- Fully split scalar CSR row 141780, above 595333. -/
theorem row_141780 : ordinaryPi (FullData.A.row (141780 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 595333) := ⟨Elkies28.K28Z001.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141780 : Fin 149155) 595333
    Elkies28.K28Z001.datum290.translatedRoot Elkies28.K28Z001.datum291.translatedRoot Elkies28.K28Z001.datum292.translatedRoot
    Elkies28.K28Z001.datum290.exponent Elkies28.K28Z001.datum291.exponent Elkies28.K28Z001.datum292.exponent
    Elkies28.K28Z001.datum290.root Elkies28.K28Z001.datum291.root Elkies28.K28Z001.datum292.root
    48707 48708 48709
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum290 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum290 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum290 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum291 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum291 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum291 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum292 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum292 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum292 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48709, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141780) =
      [(48707, 2), (48708, 2), (48709, 2)])

/-- Fully split scalar CSR row 141781, above 595379. -/
theorem row_141781 : ordinaryPi (FullData.A.row (141781 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 595379) := ⟨Elkies28.K28Z001.datum296.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141781 : Fin 149155) 595379
    Elkies28.K28Z001.datum296.translatedRoot Elkies28.K28Z001.datum297.translatedRoot Elkies28.K28Z001.datum298.translatedRoot
    Elkies28.K28Z001.datum296.exponent Elkies28.K28Z001.datum297.exponent Elkies28.K28Z001.datum298.exponent
    Elkies28.K28Z001.datum296.root Elkies28.K28Z001.datum297.root Elkies28.K28Z001.datum298.root
    48713 48714 48715
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum296 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum296 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum296 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum297 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum297 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum297 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum298 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum298 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum298 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48715, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141781) =
      [(48713, 2), (48714, 2), (48715, 2)])

/-- Fully split scalar CSR row 141782, above 595381. -/
theorem row_141782 : ordinaryPi (FullData.A.row (141782 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 595381) := ⟨Elkies28.K28Z001.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141782 : Fin 149155) 595381
    Elkies28.K28Z001.datum299.translatedRoot Elkies28.K28Z001.datum300.translatedRoot Elkies28.K28Z001.datum301.translatedRoot
    Elkies28.K28Z001.datum299.exponent Elkies28.K28Z001.datum300.exponent Elkies28.K28Z001.datum301.exponent
    Elkies28.K28Z001.datum299.root Elkies28.K28Z001.datum300.root Elkies28.K28Z001.datum301.root
    48716 48717 48718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum299 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum299 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum299 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum300 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum300 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum300 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum301 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum301 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum301 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141782) =
      [(48716, 2), (48717, 2), (48718, 2)])

/-- Fully split scalar CSR row 141783, above 595411. -/
theorem row_141783 : ordinaryPi (FullData.A.row (141783 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 595411) := ⟨Elkies28.K28Z001.datum302.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141783 : Fin 149155) 595411
    Elkies28.K28Z001.datum302.translatedRoot Elkies28.K28Z001.datum303.translatedRoot Elkies28.K28Z001.datum304.translatedRoot
    Elkies28.K28Z001.datum302.exponent Elkies28.K28Z001.datum303.exponent Elkies28.K28Z001.datum304.exponent
    Elkies28.K28Z001.datum302.root Elkies28.K28Z001.datum303.root Elkies28.K28Z001.datum304.root
    48719 48720 48721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum302 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum302 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum302 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum303 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum303 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum303 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum304 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum304 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum304 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141783) =
      [(48719, 2), (48720, 2), (48721, 2)])

/-- Fully split scalar CSR row 141784, above 595519. -/
theorem row_141784 : ordinaryPi (FullData.A.row (141784 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 595519) := ⟨Elkies28.K28Z001.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141784 : Fin 149155) 595519
    Elkies28.K28Z001.datum309.translatedRoot Elkies28.K28Z001.datum310.translatedRoot Elkies28.K28Z001.datum311.translatedRoot
    Elkies28.K28Z001.datum309.exponent Elkies28.K28Z001.datum310.exponent Elkies28.K28Z001.datum311.exponent
    Elkies28.K28Z001.datum309.root Elkies28.K28Z001.datum310.root Elkies28.K28Z001.datum311.root
    48726 48727 48728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum309 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum309 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum310 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum310 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum310 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum311 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum311 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum311 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141784) =
      [(48726, 2), (48727, 2), (48728, 2)])

/-- Fully split scalar CSR row 141785, above 595547. -/
theorem row_141785 : ordinaryPi (FullData.A.row (141785 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 595547) := ⟨Elkies28.K28Z001.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141785 : Fin 149155) 595547
    Elkies28.K28Z001.datum312.translatedRoot Elkies28.K28Z001.datum313.translatedRoot Elkies28.K28Z001.datum314.translatedRoot
    Elkies28.K28Z001.datum312.exponent Elkies28.K28Z001.datum313.exponent Elkies28.K28Z001.datum314.exponent
    Elkies28.K28Z001.datum312.root Elkies28.K28Z001.datum313.root Elkies28.K28Z001.datum314.root
    48729 48730 48731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum312 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum312 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum312 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum313 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum313 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum313 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum314 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum314 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum314 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141785) =
      [(48729, 2), (48730, 2), (48731, 2)])

/-- Fully split scalar CSR row 141786, above 595613. -/
theorem row_141786 : ordinaryPi (FullData.A.row (141786 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 595613) := ⟨Elkies28.K28Z001.datum316.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141786 : Fin 149155) 595613
    Elkies28.K28Z001.datum316.translatedRoot Elkies28.K28Z001.datum317.translatedRoot Elkies28.K28Z001.datum318.translatedRoot
    Elkies28.K28Z001.datum316.exponent Elkies28.K28Z001.datum317.exponent Elkies28.K28Z001.datum318.exponent
    Elkies28.K28Z001.datum316.root Elkies28.K28Z001.datum317.root Elkies28.K28Z001.datum318.root
    48733 48734 48735
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum316 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum316 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum316 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum317 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum317 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum317 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum318 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum318 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48735, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141786) =
      [(48733, 2), (48734, 2), (48735, 2)])

/-- Fully split scalar CSR row 141787, above 595801. -/
theorem row_141787 : ordinaryPi (FullData.A.row (141787 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 595801) := ⟨Elkies28.K28Z001.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141787 : Fin 149155) 595801
    Elkies28.K28Z001.datum326.translatedRoot Elkies28.K28Z001.datum327.translatedRoot Elkies28.K28Z001.datum328.translatedRoot
    Elkies28.K28Z001.datum326.exponent Elkies28.K28Z001.datum327.exponent Elkies28.K28Z001.datum328.exponent
    Elkies28.K28Z001.datum326.root Elkies28.K28Z001.datum327.root Elkies28.K28Z001.datum328.root
    48743 48744 48745
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum326 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum326 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum326 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum327 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum327 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum327 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum328 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum328 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum328 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48745, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141787) =
      [(48743, 2), (48744, 2), (48745, 2)])

/-- Fully split scalar CSR row 141788, above 595807. -/
theorem row_141788 : ordinaryPi (FullData.A.row (141788 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 595807) := ⟨Elkies28.K28Z001.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141788 : Fin 149155) 595807
    Elkies28.K28Z001.datum329.translatedRoot Elkies28.K28Z001.datum330.translatedRoot Elkies28.K28Z001.datum331.translatedRoot
    Elkies28.K28Z001.datum329.exponent Elkies28.K28Z001.datum330.exponent Elkies28.K28Z001.datum331.exponent
    Elkies28.K28Z001.datum329.root Elkies28.K28Z001.datum330.root Elkies28.K28Z001.datum331.root
    48746 48747 48748
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum329 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum329 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum329 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum330 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum330 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum331 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum331 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48748, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141788) =
      [(48746, 2), (48747, 2), (48748, 2)])

/-- Fully split scalar CSR row 141789, above 595939. -/
theorem row_141789 : ordinaryPi (FullData.A.row (141789 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 595939) := ⟨Elkies28.K28Z001.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141789 : Fin 149155) 595939
    Elkies28.K28Z001.datum336.translatedRoot Elkies28.K28Z001.datum337.translatedRoot Elkies28.K28Z001.datum338.translatedRoot
    Elkies28.K28Z001.datum336.exponent Elkies28.K28Z001.datum337.exponent Elkies28.K28Z001.datum338.exponent
    Elkies28.K28Z001.datum336.root Elkies28.K28Z001.datum337.root Elkies28.K28Z001.datum338.root
    48753 48754 48755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum336 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum336 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum336 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum337 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum337 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum337 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum338 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum338 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum338 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141789) =
      [(48753, 2), (48754, 2), (48755, 2)])

/-- Fully split scalar CSR row 141790, above 595967. -/
theorem row_141790 : ordinaryPi (FullData.A.row (141790 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 595967) := ⟨Elkies28.K28Z001.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141790 : Fin 149155) 595967
    Elkies28.K28Z001.datum343.translatedRoot Elkies28.K28Z001.datum344.translatedRoot Elkies28.K28Z001.datum345.translatedRoot
    Elkies28.K28Z001.datum343.exponent Elkies28.K28Z001.datum344.exponent Elkies28.K28Z001.datum345.exponent
    Elkies28.K28Z001.datum343.root Elkies28.K28Z001.datum344.root Elkies28.K28Z001.datum345.root
    48760 48761 48762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum343 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum343 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum343 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum344 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum344 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum344 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum345 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum345 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum345 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141790) =
      [(48760, 2), (48761, 2), (48762, 2)])

/-- Fully split scalar CSR row 141791, above 596021. -/
theorem row_141791 : ordinaryPi (FullData.A.row (141791 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 596021) := ⟨Elkies28.K28Z001.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141791 : Fin 149155) 596021
    Elkies28.K28Z001.datum348.translatedRoot Elkies28.K28Z001.datum349.translatedRoot Elkies28.K28Z001.datum350.translatedRoot
    Elkies28.K28Z001.datum348.exponent Elkies28.K28Z001.datum349.exponent Elkies28.K28Z001.datum350.exponent
    Elkies28.K28Z001.datum348.root Elkies28.K28Z001.datum349.root Elkies28.K28Z001.datum350.root
    48765 48766 48767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum348 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum348 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum348 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum349 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum349 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum349 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum350 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum350 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum350 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141791) =
      [(48765, 2), (48766, 2), (48767, 2)])

/-- Fully split scalar CSR row 141792, above 596047. -/
theorem row_141792 : ordinaryPi (FullData.A.row (141792 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 596047) := ⟨Elkies28.K28Z001.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141792 : Fin 149155) 596047
    Elkies28.K28Z001.datum352.translatedRoot Elkies28.K28Z001.datum353.translatedRoot Elkies28.K28Z001.datum354.translatedRoot
    Elkies28.K28Z001.datum352.exponent Elkies28.K28Z001.datum353.exponent Elkies28.K28Z001.datum354.exponent
    Elkies28.K28Z001.datum352.root Elkies28.K28Z001.datum353.root Elkies28.K28Z001.datum354.root
    48769 48770 48771
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum352 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum352 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum352 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum353 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum353 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum354 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum354 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48771, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141792) =
      [(48769, 2), (48770, 2), (48771, 2)])

/-- Fully split scalar CSR row 141793, above 596143. -/
theorem row_141793 : ordinaryPi (FullData.A.row (141793 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 596143) := ⟨Elkies28.K28Z001.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141793 : Fin 149155) 596143
    Elkies28.K28Z001.datum359.translatedRoot Elkies28.K28Z001.datum360.translatedRoot Elkies28.K28Z001.datum361.translatedRoot
    Elkies28.K28Z001.datum359.exponent Elkies28.K28Z001.datum360.exponent Elkies28.K28Z001.datum361.exponent
    Elkies28.K28Z001.datum359.root Elkies28.K28Z001.datum360.root Elkies28.K28Z001.datum361.root
    48776 48777 48778
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum359 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum359 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum359 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum360 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum360 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum360 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum361 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum361 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum361 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48778, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141793) =
      [(48776, 2), (48777, 2), (48778, 2)])

/-- Fully split scalar CSR row 141794, above 596147. -/
theorem row_141794 : ordinaryPi (FullData.A.row (141794 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 596147) := ⟨Elkies28.K28Z001.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141794 : Fin 149155) 596147
    Elkies28.K28Z001.datum362.translatedRoot Elkies28.K28Z001.datum363.translatedRoot Elkies28.K28Z001.datum364.translatedRoot
    Elkies28.K28Z001.datum362.exponent Elkies28.K28Z001.datum363.exponent Elkies28.K28Z001.datum364.exponent
    Elkies28.K28Z001.datum362.root Elkies28.K28Z001.datum363.root Elkies28.K28Z001.datum364.root
    48779 48780 48781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum362 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum362 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum362 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum363 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum363 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum364 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum364 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum364 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141794) =
      [(48779, 2), (48780, 2), (48781, 2)])

/-- Fully split scalar CSR row 141795, above 596209. -/
theorem row_141795 : ordinaryPi (FullData.A.row (141795 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 596209) := ⟨Elkies28.K28Z001.datum367.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141795 : Fin 149155) 596209
    Elkies28.K28Z001.datum367.translatedRoot Elkies28.K28Z001.datum368.translatedRoot Elkies28.K28Z001.datum369.translatedRoot
    Elkies28.K28Z001.datum367.exponent Elkies28.K28Z001.datum368.exponent Elkies28.K28Z001.datum369.exponent
    Elkies28.K28Z001.datum367.root Elkies28.K28Z001.datum368.root Elkies28.K28Z001.datum369.root
    48784 48785 48786
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum367 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum367 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum367 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum368 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum368 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum368 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum369 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum369 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48786, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141795) =
      [(48784, 2), (48785, 2), (48786, 2)])

/-- Fully split scalar CSR row 141796, above 596341. -/
theorem row_141796 : ordinaryPi (FullData.A.row (141796 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 596341) := ⟨Elkies28.K28Z001.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141796 : Fin 149155) 596341
    Elkies28.K28Z001.datum375.translatedRoot Elkies28.K28Z001.datum376.translatedRoot Elkies28.K28Z001.datum377.translatedRoot
    Elkies28.K28Z001.datum375.exponent Elkies28.K28Z001.datum376.exponent Elkies28.K28Z001.datum377.exponent
    Elkies28.K28Z001.datum375.root Elkies28.K28Z001.datum376.root Elkies28.K28Z001.datum377.root
    48792 48793 48794
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum375 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum375 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum375 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum376 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum376 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum376 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum377 ∈ Elkies28.K28C243.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum377 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum377 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48794, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141796) =
      [(48792, 2), (48793, 2), (48794, 2)])

/-- Fully split scalar CSR row 141797, above 596573. -/
theorem row_141797 : ordinaryPi (FullData.A.row (141797 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 596573) := ⟨Elkies28.K28Z001.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141797 : Fin 149155) 596573
    Elkies28.K28Z001.datum384.translatedRoot Elkies28.K28Z001.datum385.translatedRoot Elkies28.K28Z001.datum386.translatedRoot
    Elkies28.K28Z001.datum384.exponent Elkies28.K28Z001.datum385.exponent Elkies28.K28Z001.datum386.exponent
    Elkies28.K28Z001.datum384.root Elkies28.K28Z001.datum385.root Elkies28.K28Z001.datum386.root
    48801 48802 48803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum384 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum384 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum384 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum385 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum385 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum385 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum386 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum386 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum386 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141797) =
      [(48801, 2), (48802, 2), (48803, 2)])

/-- Fully split scalar CSR row 141798, above 596611. -/
theorem row_141798 : ordinaryPi (FullData.A.row (141798 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 596611) := ⟨Elkies28.K28Z001.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141798 : Fin 149155) 596611
    Elkies28.K28Z001.datum389.translatedRoot Elkies28.K28Z001.datum390.translatedRoot Elkies28.K28Z001.datum391.translatedRoot
    Elkies28.K28Z001.datum389.exponent Elkies28.K28Z001.datum390.exponent Elkies28.K28Z001.datum391.exponent
    Elkies28.K28Z001.datum389.root Elkies28.K28Z001.datum390.root Elkies28.K28Z001.datum391.root
    48806 48807 48808
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum389 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum389 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum389 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum390 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum390 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum390 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum391 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum391 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum391 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48808, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141798) =
      [(48806, 2), (48807, 2), (48808, 2)])

/-- Fully split scalar CSR row 141799, above 596663. -/
theorem row_141799 : ordinaryPi (FullData.A.row (141799 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 596663) := ⟨Elkies28.K28Z001.datum392.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141799 : Fin 149155) 596663
    Elkies28.K28Z001.datum392.translatedRoot Elkies28.K28Z001.datum393.translatedRoot Elkies28.K28Z001.datum394.translatedRoot
    Elkies28.K28Z001.datum392.exponent Elkies28.K28Z001.datum393.exponent Elkies28.K28Z001.datum394.exponent
    Elkies28.K28Z001.datum392.root Elkies28.K28Z001.datum393.root Elkies28.K28Z001.datum394.root
    48809 48810 48811
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum392 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum392 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum392 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum393 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum393 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum393 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum394 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum394 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum394 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48811, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141799) =
      [(48809, 2), (48810, 2), (48811, 2)])

/-- Fully split scalar CSR row 141800, above 596707. -/
theorem row_141800 : ordinaryPi (FullData.A.row (141800 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 596707) := ⟨Elkies28.K28Z001.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141800 : Fin 149155) 596707
    Elkies28.K28Z001.datum397.translatedRoot Elkies28.K28Z001.datum398.translatedRoot Elkies28.K28Z001.datum399.translatedRoot
    Elkies28.K28Z001.datum397.exponent Elkies28.K28Z001.datum398.exponent Elkies28.K28Z001.datum399.exponent
    Elkies28.K28Z001.datum397.root Elkies28.K28Z001.datum398.root Elkies28.K28Z001.datum399.root
    48814 48815 48816
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum397 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum397 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum397 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum398 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum398 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum398 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum399 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum399 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum399 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48816, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141800) =
      [(48814, 2), (48815, 2), (48816, 2)])

/-- Fully split scalar CSR row 141801, above 596737. -/
theorem row_141801 : ordinaryPi (FullData.A.row (141801 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 596737) := ⟨Elkies28.K28Z001.datum400.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141801 : Fin 149155) 596737
    Elkies28.K28Z001.datum400.translatedRoot Elkies28.K28Z001.datum401.translatedRoot Elkies28.K28Z001.datum402.translatedRoot
    Elkies28.K28Z001.datum400.exponent Elkies28.K28Z001.datum401.exponent Elkies28.K28Z001.datum402.exponent
    Elkies28.K28Z001.datum400.root Elkies28.K28Z001.datum401.root Elkies28.K28Z001.datum402.root
    48817 48818 48819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum400 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum400 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum400 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum401 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum401 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum401 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum402 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum402 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum402 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141801) =
      [(48817, 2), (48818, 2), (48819, 2)])

/-- Fully split scalar CSR row 141802, above 596851. -/
theorem row_141802 : ordinaryPi (FullData.A.row (141802 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 596851) := ⟨Elkies28.K28Z001.datum409.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141802 : Fin 149155) 596851
    Elkies28.K28Z001.datum409.translatedRoot Elkies28.K28Z001.datum410.translatedRoot Elkies28.K28Z001.datum411.translatedRoot
    Elkies28.K28Z001.datum409.exponent Elkies28.K28Z001.datum410.exponent Elkies28.K28Z001.datum411.exponent
    Elkies28.K28Z001.datum409.root Elkies28.K28Z001.datum410.root Elkies28.K28Z001.datum411.root
    48826 48827 48828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum409 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum409 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum409 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum410 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum410 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum410 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum411 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum411 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum411 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141802) =
      [(48826, 2), (48827, 2), (48828, 2)])

/-- Fully split scalar CSR row 141803, above 596927. -/
theorem row_141803 : ordinaryPi (FullData.A.row (141803 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 596927) := ⟨Elkies28.K28Z001.datum416.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141803 : Fin 149155) 596927
    Elkies28.K28Z001.datum416.translatedRoot Elkies28.K28Z001.datum417.translatedRoot Elkies28.K28Z001.datum418.translatedRoot
    Elkies28.K28Z001.datum416.exponent Elkies28.K28Z001.datum417.exponent Elkies28.K28Z001.datum418.exponent
    Elkies28.K28Z001.datum416.root Elkies28.K28Z001.datum417.root Elkies28.K28Z001.datum418.root
    48833 48834 48835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum416 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum416 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum416 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum417 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum417 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum417 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum418 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum418 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum418 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141803) =
      [(48833, 2), (48834, 2), (48835, 2)])

/-- Fully split scalar CSR row 141804, above 597031. -/
theorem row_141804 : ordinaryPi (FullData.A.row (141804 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 597031) := ⟨Elkies28.K28Z001.datum424.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141804 : Fin 149155) 597031
    Elkies28.K28Z001.datum424.translatedRoot Elkies28.K28Z001.datum425.translatedRoot Elkies28.K28Z001.datum426.translatedRoot
    Elkies28.K28Z001.datum424.exponent Elkies28.K28Z001.datum425.exponent Elkies28.K28Z001.datum426.exponent
    Elkies28.K28Z001.datum424.root Elkies28.K28Z001.datum425.root Elkies28.K28Z001.datum426.root
    48841 48842 48843
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum424 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum424 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum424 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum425 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum425 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum425 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum426 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum426 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum426 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48843, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141804) =
      [(48841, 2), (48842, 2), (48843, 2)])

/-- Fully split scalar CSR row 141805, above 597049. -/
theorem row_141805 : ordinaryPi (FullData.A.row (141805 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 597049) := ⟨Elkies28.K28Z001.datum427.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141805 : Fin 149155) 597049
    Elkies28.K28Z001.datum427.translatedRoot Elkies28.K28Z001.datum428.translatedRoot Elkies28.K28Z001.datum429.translatedRoot
    Elkies28.K28Z001.datum427.exponent Elkies28.K28Z001.datum428.exponent Elkies28.K28Z001.datum429.exponent
    Elkies28.K28Z001.datum427.root Elkies28.K28Z001.datum428.root Elkies28.K28Z001.datum429.root
    48844 48845 48846
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum427 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum427 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum427 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum428 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum428 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum428 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum429 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum429 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum429 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48846, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141805) =
      [(48844, 2), (48845, 2), (48846, 2)])

/-- Fully split scalar CSR row 141806, above 597383. -/
theorem row_141806 : ordinaryPi (FullData.A.row (141806 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 597383) := ⟨Elkies28.K28Z001.datum441.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141806 : Fin 149155) 597383
    Elkies28.K28Z001.datum441.translatedRoot Elkies28.K28Z001.datum442.translatedRoot Elkies28.K28Z001.datum443.translatedRoot
    Elkies28.K28Z001.datum441.exponent Elkies28.K28Z001.datum442.exponent Elkies28.K28Z001.datum443.exponent
    Elkies28.K28Z001.datum441.root Elkies28.K28Z001.datum442.root Elkies28.K28Z001.datum443.root
    48858 48859 48860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum441 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum441 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum441 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum442 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum442 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum442 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum443 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum443 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum443 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141806) =
      [(48858, 2), (48859, 2), (48860, 2)])

/-- Fully split scalar CSR row 141807, above 597407. -/
theorem row_141807 : ordinaryPi (FullData.A.row (141807 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 597407) := ⟨Elkies28.K28Z001.datum446.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141807 : Fin 149155) 597407
    Elkies28.K28Z001.datum446.translatedRoot Elkies28.K28Z001.datum447.translatedRoot Elkies28.K28Z001.datum448.translatedRoot
    Elkies28.K28Z001.datum446.exponent Elkies28.K28Z001.datum447.exponent Elkies28.K28Z001.datum448.exponent
    Elkies28.K28Z001.datum446.root Elkies28.K28Z001.datum447.root Elkies28.K28Z001.datum448.root
    48863 48864 48865
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum446 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum446 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum446 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum447 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum447 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum447 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum448 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum448 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum448 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48865, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141807) =
      [(48863, 2), (48864, 2), (48865, 2)])

/-- Fully split scalar CSR row 141808, above 597497. -/
theorem row_141808 : ordinaryPi (FullData.A.row (141808 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 597497) := ⟨Elkies28.K28Z001.datum452.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141808 : Fin 149155) 597497
    Elkies28.K28Z001.datum452.translatedRoot Elkies28.K28Z001.datum453.translatedRoot Elkies28.K28Z001.datum454.translatedRoot
    Elkies28.K28Z001.datum452.exponent Elkies28.K28Z001.datum453.exponent Elkies28.K28Z001.datum454.exponent
    Elkies28.K28Z001.datum452.root Elkies28.K28Z001.datum453.root Elkies28.K28Z001.datum454.root
    48869 48870 48871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum452 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum452 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum452 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum453 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum453 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum453 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum454 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum454 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum454 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141808) =
      [(48869, 2), (48870, 2), (48871, 2)])

/-- Fully split scalar CSR row 141809, above 597559. -/
theorem row_141809 : ordinaryPi (FullData.A.row (141809 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 597559) := ⟨Elkies28.K28Z001.datum457.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141809 : Fin 149155) 597559
    Elkies28.K28Z001.datum457.translatedRoot Elkies28.K28Z001.datum458.translatedRoot Elkies28.K28Z001.datum459.translatedRoot
    Elkies28.K28Z001.datum457.exponent Elkies28.K28Z001.datum458.exponent Elkies28.K28Z001.datum459.exponent
    Elkies28.K28Z001.datum457.root Elkies28.K28Z001.datum458.root Elkies28.K28Z001.datum459.root
    48874 48875 48876
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum457 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum457 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum457 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum458 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum458 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum458 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum459 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum459 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum459 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48876, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141809) =
      [(48874, 2), (48875, 2), (48876, 2)])

/-- Fully split scalar CSR row 141810, above 597673. -/
theorem row_141810 : ordinaryPi (FullData.A.row (141810 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 597673) := ⟨Elkies28.K28Z001.datum466.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141810 : Fin 149155) 597673
    Elkies28.K28Z001.datum466.translatedRoot Elkies28.K28Z001.datum467.translatedRoot Elkies28.K28Z001.datum468.translatedRoot
    Elkies28.K28Z001.datum466.exponent Elkies28.K28Z001.datum467.exponent Elkies28.K28Z001.datum468.exponent
    Elkies28.K28Z001.datum466.root Elkies28.K28Z001.datum467.root Elkies28.K28Z001.datum468.root
    48883 48884 48885
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum466 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum466 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum466 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum466 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum466 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum467 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum467 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum467 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum468 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum468 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum468 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48885, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141810) =
      [(48883, 2), (48884, 2), (48885, 2)])

/-- Fully split scalar CSR row 141811, above 597677. -/
theorem row_141811 : ordinaryPi (FullData.A.row (141811 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 597677) := ⟨Elkies28.K28Z001.datum469.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141811 : Fin 149155) 597677
    Elkies28.K28Z001.datum469.translatedRoot Elkies28.K28Z001.datum470.translatedRoot Elkies28.K28Z001.datum471.translatedRoot
    Elkies28.K28Z001.datum469.exponent Elkies28.K28Z001.datum470.exponent Elkies28.K28Z001.datum471.exponent
    Elkies28.K28Z001.datum469.root Elkies28.K28Z001.datum470.root Elkies28.K28Z001.datum471.root
    48886 48887 48888
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum469 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum469 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum469 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum470 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum470 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum470 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum471 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum471 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum471 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48888, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141811) =
      [(48886, 2), (48887, 2), (48888, 2)])

/-- Fully split scalar CSR row 141812, above 597769. -/
theorem row_141812 : ordinaryPi (FullData.A.row (141812 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 597769) := ⟨Elkies28.K28Z001.datum476.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141812 : Fin 149155) 597769
    Elkies28.K28Z001.datum476.translatedRoot Elkies28.K28Z001.datum477.translatedRoot Elkies28.K28Z001.datum478.translatedRoot
    Elkies28.K28Z001.datum476.exponent Elkies28.K28Z001.datum477.exponent Elkies28.K28Z001.datum478.exponent
    Elkies28.K28Z001.datum476.root Elkies28.K28Z001.datum477.root Elkies28.K28Z001.datum478.root
    48893 48894 48895
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum476 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum476 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum476 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum477 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum477 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum477 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum478 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum478 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum478 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48895, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141812) =
      [(48893, 2), (48894, 2), (48895, 2)])

/-- Fully split scalar CSR row 141813, above 598079. -/
theorem row_141813 : ordinaryPi (FullData.A.row (141813 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 598079) := ⟨Elkies28.K28Z001.datum487.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141813 : Fin 149155) 598079
    Elkies28.K28Z001.datum487.translatedRoot Elkies28.K28Z001.datum488.translatedRoot Elkies28.K28Z001.datum489.translatedRoot
    Elkies28.K28Z001.datum487.exponent Elkies28.K28Z001.datum488.exponent Elkies28.K28Z001.datum489.exponent
    Elkies28.K28Z001.datum487.root Elkies28.K28Z001.datum488.root Elkies28.K28Z001.datum489.root
    48904 48905 48906
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum487 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum487 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum487 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum488 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum488 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum488 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum489 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum489 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum489 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48906, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141813) =
      [(48904, 2), (48905, 2), (48906, 2)])

/-- Fully split scalar CSR row 141814, above 598229. -/
theorem row_141814 : ordinaryPi (FullData.A.row (141814 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 598229) := ⟨Elkies28.K28Z001.datum494.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141814 : Fin 149155) 598229
    Elkies28.K28Z001.datum494.translatedRoot Elkies28.K28Z001.datum495.translatedRoot Elkies28.K28Z001.datum496.translatedRoot
    Elkies28.K28Z001.datum494.exponent Elkies28.K28Z001.datum495.exponent Elkies28.K28Z001.datum496.exponent
    Elkies28.K28Z001.datum494.root Elkies28.K28Z001.datum495.root Elkies28.K28Z001.datum496.root
    48911 48912 48913
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum494 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum494 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum494 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum495 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum495 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum495 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum496 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum496 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum496 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48913, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141814) =
      [(48911, 2), (48912, 2), (48913, 2)])

/-- Fully split scalar CSR row 141815, above 598427. -/
theorem row_141815 : ordinaryPi (FullData.A.row (141815 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 598427) := ⟨Elkies28.K28Z001.datum502.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141815 : Fin 149155) 598427
    Elkies28.K28Z001.datum502.translatedRoot Elkies28.K28Z001.datum503.translatedRoot Elkies28.K28Z001.datum504.translatedRoot
    Elkies28.K28Z001.datum502.exponent Elkies28.K28Z001.datum503.exponent Elkies28.K28Z001.datum504.exponent
    Elkies28.K28Z001.datum502.root Elkies28.K28Z001.datum503.root Elkies28.K28Z001.datum504.root
    48919 48920 48921
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum502 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum502 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum502 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum503 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum503 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum503 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum504 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum504 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum504 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48921, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141815) =
      [(48919, 2), (48920, 2), (48921, 2)])

/-- Fully split scalar CSR row 141816, above 598487. -/
theorem row_141816 : ordinaryPi (FullData.A.row (141816 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 598487) := ⟨Elkies28.K28Z001.datum508.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141816 : Fin 149155) 598487
    Elkies28.K28Z001.datum508.translatedRoot Elkies28.K28Z001.datum509.translatedRoot Elkies28.K28Z001.datum510.translatedRoot
    Elkies28.K28Z001.datum508.exponent Elkies28.K28Z001.datum509.exponent Elkies28.K28Z001.datum510.exponent
    Elkies28.K28Z001.datum508.root Elkies28.K28Z001.datum509.root Elkies28.K28Z001.datum510.root
    48925 48926 48927
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum508 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum508 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum508 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum509 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum509 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum509 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum510 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum510 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum510 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48927, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141816) =
      [(48925, 2), (48926, 2), (48927, 2)])

/-- Fully split scalar CSR row 141817, above 598489. -/
theorem row_141817 : ordinaryPi (FullData.A.row (141817 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 598489) := ⟨Elkies28.K28Z001.datum511.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141817 : Fin 149155) 598489
    Elkies28.K28Z001.datum511.translatedRoot Elkies28.K28Z001.datum512.translatedRoot Elkies28.K28Z001.datum513.translatedRoot
    Elkies28.K28Z001.datum511.exponent Elkies28.K28Z001.datum512.exponent Elkies28.K28Z001.datum513.exponent
    Elkies28.K28Z001.datum511.root Elkies28.K28Z001.datum512.root Elkies28.K28Z001.datum513.root
    48928 48929 48930
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum511 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum511 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum511 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum512 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum512 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum512 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum513 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum513 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum513 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48930, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141817) =
      [(48928, 2), (48929, 2), (48930, 2)])

/-- Fully split scalar CSR row 141818, above 598649. -/
theorem row_141818 : ordinaryPi (FullData.A.row (141818 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 598649) := ⟨Elkies28.K28Z001.datum517.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141818 : Fin 149155) 598649
    Elkies28.K28Z001.datum517.translatedRoot Elkies28.K28Z001.datum518.translatedRoot Elkies28.K28Z001.datum519.translatedRoot
    Elkies28.K28Z001.datum517.exponent Elkies28.K28Z001.datum518.exponent Elkies28.K28Z001.datum519.exponent
    Elkies28.K28Z001.datum517.root Elkies28.K28Z001.datum518.root Elkies28.K28Z001.datum519.root
    48934 48935 48936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum517 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum517 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum517 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum518 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum518 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum518 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum519 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum519 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum519 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141818) =
      [(48934, 2), (48935, 2), (48936, 2)])

/-- Fully split scalar CSR row 141819, above 598721. -/
theorem row_141819 : ordinaryPi (FullData.A.row (141819 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 598721) := ⟨Elkies28.K28Z001.datum523.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141819 : Fin 149155) 598721
    Elkies28.K28Z001.datum523.translatedRoot Elkies28.K28Z001.datum524.translatedRoot Elkies28.K28Z001.datum525.translatedRoot
    Elkies28.K28Z001.datum523.exponent Elkies28.K28Z001.datum524.exponent Elkies28.K28Z001.datum525.exponent
    Elkies28.K28Z001.datum523.root Elkies28.K28Z001.datum524.root Elkies28.K28Z001.datum525.root
    48940 48941 48942
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum523 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum523 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum523 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum524 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum524 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum524 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum525 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum525 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum525 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48942, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141819) =
      [(48940, 2), (48941, 2), (48942, 2)])

/-- Fully split scalar CSR row 141820, above 598789. -/
theorem row_141820 : ordinaryPi (FullData.A.row (141820 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 598789) := ⟨Elkies28.K28Z001.datum529.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141820 : Fin 149155) 598789
    Elkies28.K28Z001.datum529.translatedRoot Elkies28.K28Z001.datum530.translatedRoot Elkies28.K28Z001.datum531.translatedRoot
    Elkies28.K28Z001.datum529.exponent Elkies28.K28Z001.datum530.exponent Elkies28.K28Z001.datum531.exponent
    Elkies28.K28Z001.datum529.root Elkies28.K28Z001.datum530.root Elkies28.K28Z001.datum531.root
    48946 48947 48948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum529 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum529 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum529 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum530 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum530 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum530 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum531 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum531 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum531 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141820) =
      [(48946, 2), (48947, 2), (48948, 2)])

/-- Fully split scalar CSR row 141821, above 598817. -/
theorem row_141821 : ordinaryPi (FullData.A.row (141821 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 598817) := ⟨Elkies28.K28Z001.datum532.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141821 : Fin 149155) 598817
    Elkies28.K28Z001.datum532.translatedRoot Elkies28.K28Z001.datum533.translatedRoot Elkies28.K28Z001.datum534.translatedRoot
    Elkies28.K28Z001.datum532.exponent Elkies28.K28Z001.datum533.exponent Elkies28.K28Z001.datum534.exponent
    Elkies28.K28Z001.datum532.root Elkies28.K28Z001.datum533.root Elkies28.K28Z001.datum534.root
    48949 48950 48951
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum532 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum532 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum532 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum533 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum533 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum533 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum534 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum534 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum534 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48951, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141821) =
      [(48949, 2), (48950, 2), (48951, 2)])

/-- Fully split scalar CSR row 141822, above 598841. -/
theorem row_141822 : ordinaryPi (FullData.A.row (141822 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 598841) := ⟨Elkies28.K28Z001.datum535.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141822 : Fin 149155) 598841
    Elkies28.K28Z001.datum535.translatedRoot Elkies28.K28Z001.datum536.translatedRoot Elkies28.K28Z001.datum537.translatedRoot
    Elkies28.K28Z001.datum535.exponent Elkies28.K28Z001.datum536.exponent Elkies28.K28Z001.datum537.exponent
    Elkies28.K28Z001.datum535.root Elkies28.K28Z001.datum536.root Elkies28.K28Z001.datum537.root
    48952 48953 48954
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum535 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum535 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum535 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum536 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum536 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum536 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum537 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum537 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum537 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48954, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141822) =
      [(48952, 2), (48953, 2), (48954, 2)])

/-- Fully split scalar CSR row 141823, above 598853. -/
theorem row_141823 : ordinaryPi (FullData.A.row (141823 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 598853) := ⟨Elkies28.K28Z001.datum538.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141823 : Fin 149155) 598853
    Elkies28.K28Z001.datum538.translatedRoot Elkies28.K28Z001.datum539.translatedRoot Elkies28.K28Z001.datum540.translatedRoot
    Elkies28.K28Z001.datum538.exponent Elkies28.K28Z001.datum539.exponent Elkies28.K28Z001.datum540.exponent
    Elkies28.K28Z001.datum538.root Elkies28.K28Z001.datum539.root Elkies28.K28Z001.datum540.root
    48955 48956 48957
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum538 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum538 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum538 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum539 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum539 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum539 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum540 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum540 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum540 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum540 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum540 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48957, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141823) =
      [(48955, 2), (48956, 2), (48957, 2)])

/-- Fully split scalar CSR row 141824, above 598891. -/
theorem row_141824 : ordinaryPi (FullData.A.row (141824 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 598891) := ⟨Elkies28.K28Z001.datum541.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141824 : Fin 149155) 598891
    Elkies28.K28Z001.datum541.translatedRoot Elkies28.K28Z001.datum542.translatedRoot Elkies28.K28Z001.datum543.translatedRoot
    Elkies28.K28Z001.datum541.exponent Elkies28.K28Z001.datum542.exponent Elkies28.K28Z001.datum543.exponent
    Elkies28.K28Z001.datum541.root Elkies28.K28Z001.datum542.root Elkies28.K28Z001.datum543.root
    48958 48959 48960
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum541 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum541 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum541 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum542 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum542 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum542 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum543 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum543 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum543 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48960, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141824) =
      [(48958, 2), (48959, 2), (48960, 2)])

/-- Fully split scalar CSR row 141825, above 599149. -/
theorem row_141825 : ordinaryPi (FullData.A.row (141825 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 599149) := ⟨Elkies28.K28Z001.datum555.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141825 : Fin 149155) 599149
    Elkies28.K28Z001.datum555.translatedRoot Elkies28.K28Z001.datum556.translatedRoot Elkies28.K28Z001.datum557.translatedRoot
    Elkies28.K28Z001.datum555.exponent Elkies28.K28Z001.datum556.exponent Elkies28.K28Z001.datum557.exponent
    Elkies28.K28Z001.datum555.root Elkies28.K28Z001.datum556.root Elkies28.K28Z001.datum557.root
    48972 48973 48974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum555 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum555 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum555 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum556 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum556 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum556 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum557 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum557 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum557 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141825) =
      [(48972, 2), (48973, 2), (48974, 2)])

/-- Fully split scalar CSR row 141826, above 599213. -/
theorem row_141826 : ordinaryPi (FullData.A.row (141826 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 599213) := ⟨Elkies28.K28Z001.datum559.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141826 : Fin 149155) 599213
    Elkies28.K28Z001.datum559.translatedRoot Elkies28.K28Z001.datum560.translatedRoot Elkies28.K28Z001.datum561.translatedRoot
    Elkies28.K28Z001.datum559.exponent Elkies28.K28Z001.datum560.exponent Elkies28.K28Z001.datum561.exponent
    Elkies28.K28Z001.datum559.root Elkies28.K28Z001.datum560.root Elkies28.K28Z001.datum561.root
    48976 48977 48978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum559 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum559 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum559 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum560 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum560 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum560 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum561 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum561 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum561 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141826) =
      [(48976, 2), (48977, 2), (48978, 2)])

/-- Fully split scalar CSR row 141827, above 599231. -/
theorem row_141827 : ordinaryPi (FullData.A.row (141827 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 599231) := ⟨Elkies28.K28Z001.datum562.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141827 : Fin 149155) 599231
    Elkies28.K28Z001.datum562.translatedRoot Elkies28.K28Z001.datum563.translatedRoot Elkies28.K28Z001.datum564.translatedRoot
    Elkies28.K28Z001.datum562.exponent Elkies28.K28Z001.datum563.exponent Elkies28.K28Z001.datum564.exponent
    Elkies28.K28Z001.datum562.root Elkies28.K28Z001.datum563.root Elkies28.K28Z001.datum564.root
    48979 48980 48981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum562 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum562 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum562 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum563 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum563 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum563 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum564 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum564 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum564 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141827) =
      [(48979, 2), (48980, 2), (48981, 2)])

/-- Fully split scalar CSR row 141828, above 599281. -/
theorem row_141828 : ordinaryPi (FullData.A.row (141828 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 599281) := ⟨Elkies28.K28Z001.datum566.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141828 : Fin 149155) 599281
    Elkies28.K28Z001.datum566.translatedRoot Elkies28.K28Z001.datum567.translatedRoot Elkies28.K28Z001.datum568.translatedRoot
    Elkies28.K28Z001.datum566.exponent Elkies28.K28Z001.datum567.exponent Elkies28.K28Z001.datum568.exponent
    Elkies28.K28Z001.datum566.root Elkies28.K28Z001.datum567.root Elkies28.K28Z001.datum568.root
    48983 48984 48985
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum566 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum566 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum566 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum567 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum567 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum567 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum568 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum568 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum568 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48985, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141828) =
      [(48983, 2), (48984, 2), (48985, 2)])

/-- Fully split scalar CSR row 141829, above 599341. -/
theorem row_141829 : ordinaryPi (FullData.A.row (141829 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 599341) := ⟨Elkies28.K28Z001.datum571.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141829 : Fin 149155) 599341
    Elkies28.K28Z001.datum571.translatedRoot Elkies28.K28Z001.datum572.translatedRoot Elkies28.K28Z001.datum573.translatedRoot
    Elkies28.K28Z001.datum571.exponent Elkies28.K28Z001.datum572.exponent Elkies28.K28Z001.datum573.exponent
    Elkies28.K28Z001.datum571.root Elkies28.K28Z001.datum572.root Elkies28.K28Z001.datum573.root
    48988 48989 48990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum571 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum571 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum571 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum572 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum572 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum572 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum573 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum573 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum573 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141829) =
      [(48988, 2), (48989, 2), (48990, 2)])

/-- Fully split scalar CSR row 141830, above 599371. -/
theorem row_141830 : ordinaryPi (FullData.A.row (141830 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 599371) := ⟨Elkies28.K28Z001.datum576.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141830 : Fin 149155) 599371
    Elkies28.K28Z001.datum576.translatedRoot Elkies28.K28Z001.datum577.translatedRoot Elkies28.K28Z001.datum578.translatedRoot
    Elkies28.K28Z001.datum576.exponent Elkies28.K28Z001.datum577.exponent Elkies28.K28Z001.datum578.exponent
    Elkies28.K28Z001.datum576.root Elkies28.K28Z001.datum577.root Elkies28.K28Z001.datum578.root
    48993 48994 48995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum576 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum576 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum576 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum577 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum577 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum577 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum578 ∈ Elkies28.K28C244.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum578 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum578 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141830) =
      [(48993, 2), (48994, 2), (48995, 2)])

/-- Fully split scalar CSR row 141831, above 599591. -/
theorem row_141831 : ordinaryPi (FullData.A.row (141831 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 599591) := ⟨Elkies28.K28Z001.datum586.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141831 : Fin 149155) 599591
    Elkies28.K28Z001.datum586.translatedRoot Elkies28.K28Z001.datum587.translatedRoot Elkies28.K28Z001.datum588.translatedRoot
    Elkies28.K28Z001.datum586.exponent Elkies28.K28Z001.datum587.exponent Elkies28.K28Z001.datum588.exponent
    Elkies28.K28Z001.datum586.root Elkies28.K28Z001.datum587.root Elkies28.K28Z001.datum588.root
    49003 49004 49005
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum586 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum586 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum586 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum587 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum587 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum587 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum588 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum588 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum588 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49005, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141831) =
      [(49003, 2), (49004, 2), (49005, 2)])

/-- Fully split scalar CSR row 141832, above 599629. -/
theorem row_141832 : ordinaryPi (FullData.A.row (141832 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 599629) := ⟨Elkies28.K28Z001.datum593.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141832 : Fin 149155) 599629
    Elkies28.K28Z001.datum593.translatedRoot Elkies28.K28Z001.datum594.translatedRoot Elkies28.K28Z001.datum595.translatedRoot
    Elkies28.K28Z001.datum593.exponent Elkies28.K28Z001.datum594.exponent Elkies28.K28Z001.datum595.exponent
    Elkies28.K28Z001.datum593.root Elkies28.K28Z001.datum594.root Elkies28.K28Z001.datum595.root
    49010 49011 49012
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum593 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum593 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum593 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum594 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum594 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum594 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum595 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum595 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum595 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49012, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141832) =
      [(49010, 2), (49011, 2), (49012, 2)])

/-- Fully split scalar CSR row 141833, above 599663. -/
theorem row_141833 : ordinaryPi (FullData.A.row (141833 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 599663) := ⟨Elkies28.K28Z001.datum596.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141833 : Fin 149155) 599663
    Elkies28.K28Z001.datum596.translatedRoot Elkies28.K28Z001.datum597.translatedRoot Elkies28.K28Z001.datum598.translatedRoot
    Elkies28.K28Z001.datum596.exponent Elkies28.K28Z001.datum597.exponent Elkies28.K28Z001.datum598.exponent
    Elkies28.K28Z001.datum596.root Elkies28.K28Z001.datum597.root Elkies28.K28Z001.datum598.root
    49013 49014 49015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum596 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum596 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum596 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum597 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum597 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum597 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum598 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum598 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum598 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141833) =
      [(49013, 2), (49014, 2), (49015, 2)])

/-- Fully split scalar CSR row 141834, above 599719. -/
theorem row_141834 : ordinaryPi (FullData.A.row (141834 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 599719) := ⟨Elkies28.K28Z001.datum601.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141834 : Fin 149155) 599719
    Elkies28.K28Z001.datum601.translatedRoot Elkies28.K28Z001.datum602.translatedRoot Elkies28.K28Z001.datum603.translatedRoot
    Elkies28.K28Z001.datum601.exponent Elkies28.K28Z001.datum602.exponent Elkies28.K28Z001.datum603.exponent
    Elkies28.K28Z001.datum601.root Elkies28.K28Z001.datum602.root Elkies28.K28Z001.datum603.root
    49018 49019 49020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum601 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum601 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum601 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum602 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum602 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum602 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum603 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum603 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum603 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141834) =
      [(49018, 2), (49019, 2), (49020, 2)])

/-- Fully split scalar CSR row 141835, above 599899. -/
theorem row_141835 : ordinaryPi (FullData.A.row (141835 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 599899) := ⟨Elkies28.K28Z001.datum610.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141835 : Fin 149155) 599899
    Elkies28.K28Z001.datum610.translatedRoot Elkies28.K28Z001.datum611.translatedRoot Elkies28.K28Z001.datum612.translatedRoot
    Elkies28.K28Z001.datum610.exponent Elkies28.K28Z001.datum611.exponent Elkies28.K28Z001.datum612.exponent
    Elkies28.K28Z001.datum610.root Elkies28.K28Z001.datum611.root Elkies28.K28Z001.datum612.root
    49027 49028 49029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum610 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum610 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum610 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum611 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum611 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum611 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum612 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum612 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum612 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141835) =
      [(49027, 2), (49028, 2), (49029, 2)])

/-- Fully split scalar CSR row 141836, above 599959. -/
theorem row_141836 : ordinaryPi (FullData.A.row (141836 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 599959) := ⟨Elkies28.K28Z001.datum614.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141836 : Fin 149155) 599959
    Elkies28.K28Z001.datum614.translatedRoot Elkies28.K28Z001.datum615.translatedRoot Elkies28.K28Z001.datum616.translatedRoot
    Elkies28.K28Z001.datum614.exponent Elkies28.K28Z001.datum615.exponent Elkies28.K28Z001.datum616.exponent
    Elkies28.K28Z001.datum614.root Elkies28.K28Z001.datum615.root Elkies28.K28Z001.datum616.root
    49031 49032 49033
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum614 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum614 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum614 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum614 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum614 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum615 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum615 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum615 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum616 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum616 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum616 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49033, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141836) =
      [(49031, 2), (49032, 2), (49033, 2)])

/-- Fully split scalar CSR row 141837, above 600269. -/
theorem row_141837 : ordinaryPi (FullData.A.row (141837 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 600269) := ⟨Elkies28.K28Z001.datum633.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141837 : Fin 149155) 600269
    Elkies28.K28Z001.datum633.translatedRoot Elkies28.K28Z001.datum634.translatedRoot Elkies28.K28Z001.datum635.translatedRoot
    Elkies28.K28Z001.datum633.exponent Elkies28.K28Z001.datum634.exponent Elkies28.K28Z001.datum635.exponent
    Elkies28.K28Z001.datum633.root Elkies28.K28Z001.datum634.root Elkies28.K28Z001.datum635.root
    49050 49051 49052
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum633 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum633 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum633 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum634 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum634 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum634 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum635 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum635 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum635 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49052, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141837) =
      [(49050, 2), (49051, 2), (49052, 2)])

/-- Fully split scalar CSR row 141838, above 600307. -/
theorem row_141838 : ordinaryPi (FullData.A.row (141838 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 600307) := ⟨Elkies28.K28Z001.datum638.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141838 : Fin 149155) 600307
    Elkies28.K28Z001.datum638.translatedRoot Elkies28.K28Z001.datum639.translatedRoot Elkies28.K28Z001.datum640.translatedRoot
    Elkies28.K28Z001.datum638.exponent Elkies28.K28Z001.datum639.exponent Elkies28.K28Z001.datum640.exponent
    Elkies28.K28Z001.datum638.root Elkies28.K28Z001.datum639.root Elkies28.K28Z001.datum640.root
    49055 49056 49057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum638 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum638 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum638 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum639 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum639 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum639 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum640 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum640 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum640 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141838) =
      [(49055, 2), (49056, 2), (49057, 2)])

/-- Fully split scalar CSR row 141839, above 600317. -/
theorem row_141839 : ordinaryPi (FullData.A.row (141839 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 600317) := ⟨Elkies28.K28Z001.datum641.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141839 : Fin 149155) 600317
    Elkies28.K28Z001.datum641.translatedRoot Elkies28.K28Z001.datum642.translatedRoot Elkies28.K28Z001.datum643.translatedRoot
    Elkies28.K28Z001.datum641.exponent Elkies28.K28Z001.datum642.exponent Elkies28.K28Z001.datum643.exponent
    Elkies28.K28Z001.datum641.root Elkies28.K28Z001.datum642.root Elkies28.K28Z001.datum643.root
    49058 49059 49060
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum641 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum641 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum641 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum642 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum642 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum642 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum643 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum643 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum643 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49060, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141839) =
      [(49058, 2), (49059, 2), (49060, 2)])

/-- Fully split scalar CSR row 141840, above 600407. -/
theorem row_141840 : ordinaryPi (FullData.A.row (141840 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 600407) := ⟨Elkies28.K28Z001.datum645.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141840 : Fin 149155) 600407
    Elkies28.K28Z001.datum645.translatedRoot Elkies28.K28Z001.datum646.translatedRoot Elkies28.K28Z001.datum647.translatedRoot
    Elkies28.K28Z001.datum645.exponent Elkies28.K28Z001.datum646.exponent Elkies28.K28Z001.datum647.exponent
    Elkies28.K28Z001.datum645.root Elkies28.K28Z001.datum646.root Elkies28.K28Z001.datum647.root
    49062 49063 49064
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum645 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum645 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum645 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum646 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum646 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum646 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum647 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum647 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum647 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49064, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141840) =
      [(49062, 2), (49063, 2), (49064, 2)])

/-- Fully split scalar CSR row 141841, above 600421. -/
theorem row_141841 : ordinaryPi (FullData.A.row (141841 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 600421) := ⟨Elkies28.K28Z001.datum648.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141841 : Fin 149155) 600421
    Elkies28.K28Z001.datum648.translatedRoot Elkies28.K28Z001.datum649.translatedRoot Elkies28.K28Z001.datum650.translatedRoot
    Elkies28.K28Z001.datum648.exponent Elkies28.K28Z001.datum649.exponent Elkies28.K28Z001.datum650.exponent
    Elkies28.K28Z001.datum648.root Elkies28.K28Z001.datum649.root Elkies28.K28Z001.datum650.root
    49065 49066 49067
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum648 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum648 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum648 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum649 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum649 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum649 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum650 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum650 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum650 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49067, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141841) =
      [(49065, 2), (49066, 2), (49067, 2)])

/-- Fully split scalar CSR row 141842, above 600451. -/
theorem row_141842 : ordinaryPi (FullData.A.row (141842 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 600451) := ⟨Elkies28.K28Z001.datum653.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141842 : Fin 149155) 600451
    Elkies28.K28Z001.datum653.translatedRoot Elkies28.K28Z001.datum654.translatedRoot Elkies28.K28Z001.datum655.translatedRoot
    Elkies28.K28Z001.datum653.exponent Elkies28.K28Z001.datum654.exponent Elkies28.K28Z001.datum655.exponent
    Elkies28.K28Z001.datum653.root Elkies28.K28Z001.datum654.root Elkies28.K28Z001.datum655.root
    49070 49071 49072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum653 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum653 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum653 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum654 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum654 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum654 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum655 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum655 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum655 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141842) =
      [(49070, 2), (49071, 2), (49072, 2)])

/-- Fully split scalar CSR row 141843, above 600577. -/
theorem row_141843 : ordinaryPi (FullData.A.row (141843 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 600577) := ⟨Elkies28.K28Z001.datum661.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141843 : Fin 149155) 600577
    Elkies28.K28Z001.datum661.translatedRoot Elkies28.K28Z001.datum662.translatedRoot Elkies28.K28Z001.datum663.translatedRoot
    Elkies28.K28Z001.datum661.exponent Elkies28.K28Z001.datum662.exponent Elkies28.K28Z001.datum663.exponent
    Elkies28.K28Z001.datum661.root Elkies28.K28Z001.datum662.root Elkies28.K28Z001.datum663.root
    49078 49079 49080
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum661 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum661 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum661 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum662 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum662 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum662 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum663 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum663 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum663 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49080, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141843) =
      [(49078, 2), (49079, 2), (49080, 2)])

/-- Fully split scalar CSR row 141844, above 600659. -/
theorem row_141844 : ordinaryPi (FullData.A.row (141844 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 600659) := ⟨Elkies28.K28Z001.datum666.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141844 : Fin 149155) 600659
    Elkies28.K28Z001.datum666.translatedRoot Elkies28.K28Z001.datum667.translatedRoot Elkies28.K28Z001.datum668.translatedRoot
    Elkies28.K28Z001.datum666.exponent Elkies28.K28Z001.datum667.exponent Elkies28.K28Z001.datum668.exponent
    Elkies28.K28Z001.datum666.root Elkies28.K28Z001.datum667.root Elkies28.K28Z001.datum668.root
    49083 49084 49085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum666 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum666 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum666 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum667 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum667 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum667 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum668 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum668 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum668 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141844) =
      [(49083, 2), (49084, 2), (49085, 2)])

/-- Fully split scalar CSR row 141845, above 600877. -/
theorem row_141845 : ordinaryPi (FullData.A.row (141845 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 600877) := ⟨Elkies28.K28Z001.datum674.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141845 : Fin 149155) 600877
    Elkies28.K28Z001.datum674.translatedRoot Elkies28.K28Z001.datum675.translatedRoot Elkies28.K28Z001.datum676.translatedRoot
    Elkies28.K28Z001.datum674.exponent Elkies28.K28Z001.datum675.exponent Elkies28.K28Z001.datum676.exponent
    Elkies28.K28Z001.datum674.root Elkies28.K28Z001.datum675.root Elkies28.K28Z001.datum676.root
    49091 49092 49093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum674 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum674 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum674 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum675 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum675 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum675 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum676 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum676 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum676 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141845) =
      [(49091, 2), (49092, 2), (49093, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
