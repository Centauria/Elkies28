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
/-- Fully split scalar CSR row 147146, above 1032607. -/
theorem row_147146 : ordinaryPi (FullData.A.row (147146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1032607) := ⟨Elkies28.K28Z033.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147146 : Fin 149155) 1032607
    Elkies28.K28Z033.datum383.translatedRoot Elkies28.K28Z033.datum384.translatedRoot Elkies28.K28Z033.datum385.translatedRoot
    Elkies28.K28Z033.datum383.exponent Elkies28.K28Z033.datum384.exponent Elkies28.K28Z033.datum385.exponent
    Elkies28.K28Z033.datum383.root Elkies28.K28Z033.datum384.root Elkies28.K28Z033.datum385.root
    80800 80801 80802
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum383 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum383 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum383 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum384 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum384 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum384 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum385 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum385 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum385 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80802, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147146) =
      [(80800, 2), (80801, 2), (80802, 2)])

/-- Fully split scalar CSR row 147147, above 1032617. -/
theorem row_147147 : ordinaryPi (FullData.A.row (147147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1032617) := ⟨Elkies28.K28Z033.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147147 : Fin 149155) 1032617
    Elkies28.K28Z033.datum386.translatedRoot Elkies28.K28Z033.datum387.translatedRoot Elkies28.K28Z033.datum388.translatedRoot
    Elkies28.K28Z033.datum386.exponent Elkies28.K28Z033.datum387.exponent Elkies28.K28Z033.datum388.exponent
    Elkies28.K28Z033.datum386.root Elkies28.K28Z033.datum387.root Elkies28.K28Z033.datum388.root
    80803 80804 80805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum386 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum386 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum386 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum387 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum387 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum387 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum388 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum388 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum388 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147147) =
      [(80803, 2), (80804, 2), (80805, 2)])

/-- Fully split scalar CSR row 147148, above 1032799. -/
theorem row_147148 : ordinaryPi (FullData.A.row (147148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1032799) := ⟨Elkies28.K28Z033.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147148 : Fin 149155) 1032799
    Elkies28.K28Z033.datum396.translatedRoot Elkies28.K28Z033.datum397.translatedRoot Elkies28.K28Z033.datum398.translatedRoot
    Elkies28.K28Z033.datum396.exponent Elkies28.K28Z033.datum397.exponent Elkies28.K28Z033.datum398.exponent
    Elkies28.K28Z033.datum396.root Elkies28.K28Z033.datum397.root Elkies28.K28Z033.datum398.root
    80813 80814 80815
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum396 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum396 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum396 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum397 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum397 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum397 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum398 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum398 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum398 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80815, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147148) =
      [(80813, 2), (80814, 2), (80815, 2)])

/-- Fully split scalar CSR row 147149, above 1032881. -/
theorem row_147149 : ordinaryPi (FullData.A.row (147149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1032881) := ⟨Elkies28.K28Z033.datum404.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147149 : Fin 149155) 1032881
    Elkies28.K28Z033.datum404.translatedRoot Elkies28.K28Z033.datum405.translatedRoot Elkies28.K28Z033.datum406.translatedRoot
    Elkies28.K28Z033.datum404.exponent Elkies28.K28Z033.datum405.exponent Elkies28.K28Z033.datum406.exponent
    Elkies28.K28Z033.datum404.root Elkies28.K28Z033.datum405.root Elkies28.K28Z033.datum406.root
    80821 80822 80823
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum404 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum404 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum404 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum405 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum405 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum405 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum406 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum406 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum406 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80823, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147149) =
      [(80821, 2), (80822, 2), (80823, 2)])

/-- Fully split scalar CSR row 147150, above 1032901. -/
theorem row_147150 : ordinaryPi (FullData.A.row (147150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1032901) := ⟨Elkies28.K28Z033.datum408.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147150 : Fin 149155) 1032901
    Elkies28.K28Z033.datum408.translatedRoot Elkies28.K28Z033.datum409.translatedRoot Elkies28.K28Z033.datum410.translatedRoot
    Elkies28.K28Z033.datum408.exponent Elkies28.K28Z033.datum409.exponent Elkies28.K28Z033.datum410.exponent
    Elkies28.K28Z033.datum408.root Elkies28.K28Z033.datum409.root Elkies28.K28Z033.datum410.root
    80825 80826 80827
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum408 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum408 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum408 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum409 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum409 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum409 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum410 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum410 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum410 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80827, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147150) =
      [(80825, 2), (80826, 2), (80827, 2)])

/-- Fully split scalar CSR row 147151, above 1032961. -/
theorem row_147151 : ordinaryPi (FullData.A.row (147151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1032961) := ⟨Elkies28.K28Z033.datum413.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147151 : Fin 149155) 1032961
    Elkies28.K28Z033.datum413.translatedRoot Elkies28.K28Z033.datum414.translatedRoot Elkies28.K28Z033.datum415.translatedRoot
    Elkies28.K28Z033.datum413.exponent Elkies28.K28Z033.datum414.exponent Elkies28.K28Z033.datum415.exponent
    Elkies28.K28Z033.datum413.root Elkies28.K28Z033.datum414.root Elkies28.K28Z033.datum415.root
    80830 80831 80832
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum413 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum413 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum413 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum414 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum414 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum414 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum414 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum414 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum415 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum415 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum415 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80832, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147151) =
      [(80830, 2), (80831, 2), (80832, 2)])

/-- Fully split scalar CSR row 147152, above 1033007. -/
theorem row_147152 : ordinaryPi (FullData.A.row (147152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033007) := ⟨Elkies28.K28Z033.datum416.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147152 : Fin 149155) 1033007
    Elkies28.K28Z033.datum416.translatedRoot Elkies28.K28Z033.datum417.translatedRoot Elkies28.K28Z033.datum418.translatedRoot
    Elkies28.K28Z033.datum416.exponent Elkies28.K28Z033.datum417.exponent Elkies28.K28Z033.datum418.exponent
    Elkies28.K28Z033.datum416.root Elkies28.K28Z033.datum417.root Elkies28.K28Z033.datum418.root
    80833 80834 80835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum416 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum416 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum416 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum417 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum417 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum417 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum418 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum418 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum418 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147152) =
      [(80833, 2), (80834, 2), (80835, 2)])

/-- Fully split scalar CSR row 147153, above 1033057. -/
theorem row_147153 : ordinaryPi (FullData.A.row (147153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033057) := ⟨Elkies28.K28Z033.datum420.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147153 : Fin 149155) 1033057
    Elkies28.K28Z033.datum420.translatedRoot Elkies28.K28Z033.datum421.translatedRoot Elkies28.K28Z033.datum422.translatedRoot
    Elkies28.K28Z033.datum420.exponent Elkies28.K28Z033.datum421.exponent Elkies28.K28Z033.datum422.exponent
    Elkies28.K28Z033.datum420.root Elkies28.K28Z033.datum421.root Elkies28.K28Z033.datum422.root
    80837 80838 80839
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum420 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum420 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum420 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum421 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum421 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum421 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum422 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum422 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum422 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80839, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147153) =
      [(80837, 2), (80838, 2), (80839, 2)])

/-- Fully split scalar CSR row 147154, above 1033297. -/
theorem row_147154 : ordinaryPi (FullData.A.row (147154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033297) := ⟨Elkies28.K28Z033.datum431.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147154 : Fin 149155) 1033297
    Elkies28.K28Z033.datum431.translatedRoot Elkies28.K28Z033.datum432.translatedRoot Elkies28.K28Z033.datum433.translatedRoot
    Elkies28.K28Z033.datum431.exponent Elkies28.K28Z033.datum432.exponent Elkies28.K28Z033.datum433.exponent
    Elkies28.K28Z033.datum431.root Elkies28.K28Z033.datum432.root Elkies28.K28Z033.datum433.root
    80848 80849 80850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum431 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum431 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum431 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum432 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum432 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum432 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum433 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum433 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum433 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147154) =
      [(80848, 2), (80849, 2), (80850, 2)])

/-- Fully split scalar CSR row 147155, above 1033309. -/
theorem row_147155 : ordinaryPi (FullData.A.row (147155 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033309) := ⟨Elkies28.K28Z033.datum435.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147155 : Fin 149155) 1033309
    Elkies28.K28Z033.datum435.translatedRoot Elkies28.K28Z033.datum436.translatedRoot Elkies28.K28Z033.datum437.translatedRoot
    Elkies28.K28Z033.datum435.exponent Elkies28.K28Z033.datum436.exponent Elkies28.K28Z033.datum437.exponent
    Elkies28.K28Z033.datum435.root Elkies28.K28Z033.datum436.root Elkies28.K28Z033.datum437.root
    80852 80853 80854
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum435 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum435 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum435 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum436 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum436 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum436 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum437 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum437 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum437 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80854, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147155) =
      [(80852, 2), (80853, 2), (80854, 2)])

/-- Fully split scalar CSR row 147156, above 1033349. -/
theorem row_147156 : ordinaryPi (FullData.A.row (147156 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033349) := ⟨Elkies28.K28Z033.datum440.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147156 : Fin 149155) 1033349
    Elkies28.K28Z033.datum440.translatedRoot Elkies28.K28Z033.datum441.translatedRoot Elkies28.K28Z033.datum442.translatedRoot
    Elkies28.K28Z033.datum440.exponent Elkies28.K28Z033.datum441.exponent Elkies28.K28Z033.datum442.exponent
    Elkies28.K28Z033.datum440.root Elkies28.K28Z033.datum441.root Elkies28.K28Z033.datum442.root
    80857 80858 80859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum440 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum440 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum440 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum441 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum441 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum441 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum442 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum442 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum442 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147156) =
      [(80857, 2), (80858, 2), (80859, 2)])

/-- Fully split scalar CSR row 147157, above 1033381. -/
theorem row_147157 : ordinaryPi (FullData.A.row (147157 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033381) := ⟨Elkies28.K28Z033.datum445.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147157 : Fin 149155) 1033381
    Elkies28.K28Z033.datum445.translatedRoot Elkies28.K28Z033.datum446.translatedRoot Elkies28.K28Z033.datum447.translatedRoot
    Elkies28.K28Z033.datum445.exponent Elkies28.K28Z033.datum446.exponent Elkies28.K28Z033.datum447.exponent
    Elkies28.K28Z033.datum445.root Elkies28.K28Z033.datum446.root Elkies28.K28Z033.datum447.root
    80862 80863 80864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum445 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum445 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum445 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum446 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum446 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum446 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum447 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum447 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum447 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147157) =
      [(80862, 2), (80863, 2), (80864, 2)])

/-- Fully split scalar CSR row 147158, above 1033421. -/
theorem row_147158 : ordinaryPi (FullData.A.row (147158 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033421) := ⟨Elkies28.K28Z033.datum448.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147158 : Fin 149155) 1033421
    Elkies28.K28Z033.datum448.translatedRoot Elkies28.K28Z033.datum449.translatedRoot Elkies28.K28Z033.datum450.translatedRoot
    Elkies28.K28Z033.datum448.exponent Elkies28.K28Z033.datum449.exponent Elkies28.K28Z033.datum450.exponent
    Elkies28.K28Z033.datum448.root Elkies28.K28Z033.datum449.root Elkies28.K28Z033.datum450.root
    80865 80866 80867
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum448 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum448 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum448 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum449 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum449 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum449 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum450 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum450 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum450 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80867, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147158) =
      [(80865, 2), (80866, 2), (80867, 2)])

/-- Fully split scalar CSR row 147159, above 1033427. -/
theorem row_147159 : ordinaryPi (FullData.A.row (147159 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033427) := ⟨Elkies28.K28Z033.datum452.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147159 : Fin 149155) 1033427
    Elkies28.K28Z033.datum452.translatedRoot Elkies28.K28Z033.datum453.translatedRoot Elkies28.K28Z033.datum454.translatedRoot
    Elkies28.K28Z033.datum452.exponent Elkies28.K28Z033.datum453.exponent Elkies28.K28Z033.datum454.exponent
    Elkies28.K28Z033.datum452.root Elkies28.K28Z033.datum453.root Elkies28.K28Z033.datum454.root
    80869 80870 80871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum452 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum452 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum452 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum453 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum453 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum453 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum454 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum454 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum454 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147159) =
      [(80869, 2), (80870, 2), (80871, 2)])

/-- Fully split scalar CSR row 147160, above 1033441. -/
theorem row_147160 : ordinaryPi (FullData.A.row (147160 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033441) := ⟨Elkies28.K28Z033.datum455.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147160 : Fin 149155) 1033441
    Elkies28.K28Z033.datum455.translatedRoot Elkies28.K28Z033.datum456.translatedRoot Elkies28.K28Z033.datum457.translatedRoot
    Elkies28.K28Z033.datum455.exponent Elkies28.K28Z033.datum456.exponent Elkies28.K28Z033.datum457.exponent
    Elkies28.K28Z033.datum455.root Elkies28.K28Z033.datum456.root Elkies28.K28Z033.datum457.root
    80872 80873 80874
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum455 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum455 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum455 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum456 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum456 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum456 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum457 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum457 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum457 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80874, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147160) =
      [(80872, 2), (80873, 2), (80874, 2)])

/-- Fully split scalar CSR row 147161, above 1033469. -/
theorem row_147161 : ordinaryPi (FullData.A.row (147161 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033469) := ⟨Elkies28.K28Z033.datum460.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147161 : Fin 149155) 1033469
    Elkies28.K28Z033.datum460.translatedRoot Elkies28.K28Z033.datum461.translatedRoot Elkies28.K28Z033.datum462.translatedRoot
    Elkies28.K28Z033.datum460.exponent Elkies28.K28Z033.datum461.exponent Elkies28.K28Z033.datum462.exponent
    Elkies28.K28Z033.datum460.root Elkies28.K28Z033.datum461.root Elkies28.K28Z033.datum462.root
    80877 80878 80879
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum460 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum460 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum460 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum461 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum461 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum461 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum462 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum462 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum462 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80879, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147161) =
      [(80877, 2), (80878, 2), (80879, 2)])

/-- Fully split scalar CSR row 147162, above 1033489. -/
theorem row_147162 : ordinaryPi (FullData.A.row (147162 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033489) := ⟨Elkies28.K28Z033.datum463.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147162 : Fin 149155) 1033489
    Elkies28.K28Z033.datum463.translatedRoot Elkies28.K28Z033.datum464.translatedRoot Elkies28.K28Z033.datum465.translatedRoot
    Elkies28.K28Z033.datum463.exponent Elkies28.K28Z033.datum464.exponent Elkies28.K28Z033.datum465.exponent
    Elkies28.K28Z033.datum463.root Elkies28.K28Z033.datum464.root Elkies28.K28Z033.datum465.root
    80880 80881 80882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum463 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum463 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum463 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum464 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum464 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum464 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum465 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum465 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum465 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147162) =
      [(80880, 2), (80881, 2), (80882, 2)])

/-- Fully split scalar CSR row 147163, above 1033537. -/
theorem row_147163 : ordinaryPi (FullData.A.row (147163 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033537) := ⟨Elkies28.K28Z033.datum468.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147163 : Fin 149155) 1033537
    Elkies28.K28Z033.datum468.translatedRoot Elkies28.K28Z033.datum469.translatedRoot Elkies28.K28Z033.datum470.translatedRoot
    Elkies28.K28Z033.datum468.exponent Elkies28.K28Z033.datum469.exponent Elkies28.K28Z033.datum470.exponent
    Elkies28.K28Z033.datum468.root Elkies28.K28Z033.datum469.root Elkies28.K28Z033.datum470.root
    80885 80886 80887
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum468 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum468 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum468 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum469 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum469 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum469 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum470 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum470 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum470 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80887, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147163) =
      [(80885, 2), (80886, 2), (80887, 2)])

/-- Fully split scalar CSR row 147164, above 1033567. -/
theorem row_147164 : ordinaryPi (FullData.A.row (147164 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033567) := ⟨Elkies28.K28Z033.datum473.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147164 : Fin 149155) 1033567
    Elkies28.K28Z033.datum473.translatedRoot Elkies28.K28Z033.datum474.translatedRoot Elkies28.K28Z033.datum475.translatedRoot
    Elkies28.K28Z033.datum473.exponent Elkies28.K28Z033.datum474.exponent Elkies28.K28Z033.datum475.exponent
    Elkies28.K28Z033.datum473.root Elkies28.K28Z033.datum474.root Elkies28.K28Z033.datum475.root
    80890 80891 80892
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum473 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum473 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum473 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum474 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum474 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum474 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum475 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum475 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum475 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80892, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147164) =
      [(80890, 2), (80891, 2), (80892, 2)])

/-- Fully split scalar CSR row 147165, above 1033741. -/
theorem row_147165 : ordinaryPi (FullData.A.row (147165 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033741) := ⟨Elkies28.K28Z033.datum478.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147165 : Fin 149155) 1033741
    Elkies28.K28Z033.datum478.translatedRoot Elkies28.K28Z033.datum479.translatedRoot Elkies28.K28Z033.datum480.translatedRoot
    Elkies28.K28Z033.datum478.exponent Elkies28.K28Z033.datum479.exponent Elkies28.K28Z033.datum480.exponent
    Elkies28.K28Z033.datum478.root Elkies28.K28Z033.datum479.root Elkies28.K28Z033.datum480.root
    80895 80896 80897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum478 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum478 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum478 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum479 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum479 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum479 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum480 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum480 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum480 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147165) =
      [(80895, 2), (80896, 2), (80897, 2)])

/-- Fully split scalar CSR row 147166, above 1033759. -/
theorem row_147166 : ordinaryPi (FullData.A.row (147166 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033759) := ⟨Elkies28.K28Z033.datum482.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147166 : Fin 149155) 1033759
    Elkies28.K28Z033.datum482.translatedRoot Elkies28.K28Z033.datum483.translatedRoot Elkies28.K28Z033.datum484.translatedRoot
    Elkies28.K28Z033.datum482.exponent Elkies28.K28Z033.datum483.exponent Elkies28.K28Z033.datum484.exponent
    Elkies28.K28Z033.datum482.root Elkies28.K28Z033.datum483.root Elkies28.K28Z033.datum484.root
    80899 80900 80901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum482 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum482 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum482 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum483 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum483 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum483 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum484 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum484 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum484 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147166) =
      [(80899, 2), (80900, 2), (80901, 2)])

/-- Fully split scalar CSR row 147167, above 1033777. -/
theorem row_147167 : ordinaryPi (FullData.A.row (147167 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033777) := ⟨Elkies28.K28Z033.datum485.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147167 : Fin 149155) 1033777
    Elkies28.K28Z033.datum485.translatedRoot Elkies28.K28Z033.datum486.translatedRoot Elkies28.K28Z033.datum487.translatedRoot
    Elkies28.K28Z033.datum485.exponent Elkies28.K28Z033.datum486.exponent Elkies28.K28Z033.datum487.exponent
    Elkies28.K28Z033.datum485.root Elkies28.K28Z033.datum486.root Elkies28.K28Z033.datum487.root
    80902 80903 80904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum485 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum485 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum485 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum486 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum486 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum486 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum487 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum487 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum487 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147167) =
      [(80902, 2), (80903, 2), (80904, 2)])

/-- Fully split scalar CSR row 147168, above 1033829. -/
theorem row_147168 : ordinaryPi (FullData.A.row (147168 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1033829) := ⟨Elkies28.K28Z033.datum492.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147168 : Fin 149155) 1033829
    Elkies28.K28Z033.datum492.translatedRoot Elkies28.K28Z033.datum493.translatedRoot Elkies28.K28Z033.datum494.translatedRoot
    Elkies28.K28Z033.datum492.exponent Elkies28.K28Z033.datum493.exponent Elkies28.K28Z033.datum494.exponent
    Elkies28.K28Z033.datum492.root Elkies28.K28Z033.datum493.root Elkies28.K28Z033.datum494.root
    80909 80910 80911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum492 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum492 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum492 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum493 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum493 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum493 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum494 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum494 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum494 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147168) =
      [(80909, 2), (80910, 2), (80911, 2)])

/-- Fully split scalar CSR row 147169, above 1034147. -/
theorem row_147169 : ordinaryPi (FullData.A.row (147169 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1034147) := ⟨Elkies28.K28Z033.datum506.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147169 : Fin 149155) 1034147
    Elkies28.K28Z033.datum506.translatedRoot Elkies28.K28Z033.datum507.translatedRoot Elkies28.K28Z033.datum508.translatedRoot
    Elkies28.K28Z033.datum506.exponent Elkies28.K28Z033.datum507.exponent Elkies28.K28Z033.datum508.exponent
    Elkies28.K28Z033.datum506.root Elkies28.K28Z033.datum507.root Elkies28.K28Z033.datum508.root
    80923 80924 80925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum506 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum506 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum506 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum507 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum507 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum507 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum508 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum508 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum508 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147169) =
      [(80923, 2), (80924, 2), (80925, 2)])

/-- Fully split scalar CSR row 147170, above 1034167. -/
theorem row_147170 : ordinaryPi (FullData.A.row (147170 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1034167) := ⟨Elkies28.K28Z033.datum509.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147170 : Fin 149155) 1034167
    Elkies28.K28Z033.datum509.translatedRoot Elkies28.K28Z033.datum510.translatedRoot Elkies28.K28Z033.datum511.translatedRoot
    Elkies28.K28Z033.datum509.exponent Elkies28.K28Z033.datum510.exponent Elkies28.K28Z033.datum511.exponent
    Elkies28.K28Z033.datum509.root Elkies28.K28Z033.datum510.root Elkies28.K28Z033.datum511.root
    80926 80927 80928
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum509 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum509 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum509 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum510 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum510 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum510 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum511 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum511 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum511 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80928, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147170) =
      [(80926, 2), (80927, 2), (80928, 2)])

/-- Fully split scalar CSR row 147171, above 1034183. -/
theorem row_147171 : ordinaryPi (FullData.A.row (147171 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1034183) := ⟨Elkies28.K28Z033.datum514.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147171 : Fin 149155) 1034183
    Elkies28.K28Z033.datum514.translatedRoot Elkies28.K28Z033.datum515.translatedRoot Elkies28.K28Z033.datum516.translatedRoot
    Elkies28.K28Z033.datum514.exponent Elkies28.K28Z033.datum515.exponent Elkies28.K28Z033.datum516.exponent
    Elkies28.K28Z033.datum514.root Elkies28.K28Z033.datum515.root Elkies28.K28Z033.datum516.root
    80931 80932 80933
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum514 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum514 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum514 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum515 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum515 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum515 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum516 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum516 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum516 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80933, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147171) =
      [(80931, 2), (80932, 2), (80933, 2)])

/-- Fully split scalar CSR row 147172, above 1034309. -/
theorem row_147172 : ordinaryPi (FullData.A.row (147172 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1034309) := ⟨Elkies28.K28Z033.datum526.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147172 : Fin 149155) 1034309
    Elkies28.K28Z033.datum526.translatedRoot Elkies28.K28Z033.datum527.translatedRoot Elkies28.K28Z033.datum528.translatedRoot
    Elkies28.K28Z033.datum526.exponent Elkies28.K28Z033.datum527.exponent Elkies28.K28Z033.datum528.exponent
    Elkies28.K28Z033.datum526.root Elkies28.K28Z033.datum527.root Elkies28.K28Z033.datum528.root
    80943 80944 80945
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum526 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum526 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum526 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum527 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum527 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum527 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum528 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum528 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum528 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80945, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147172) =
      [(80943, 2), (80944, 2), (80945, 2)])

/-- Fully split scalar CSR row 147173, above 1034419. -/
theorem row_147173 : ordinaryPi (FullData.A.row (147173 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1034419) := ⟨Elkies28.K28Z033.datum531.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147173 : Fin 149155) 1034419
    Elkies28.K28Z033.datum531.translatedRoot Elkies28.K28Z033.datum532.translatedRoot Elkies28.K28Z033.datum533.translatedRoot
    Elkies28.K28Z033.datum531.exponent Elkies28.K28Z033.datum532.exponent Elkies28.K28Z033.datum533.exponent
    Elkies28.K28Z033.datum531.root Elkies28.K28Z033.datum532.root Elkies28.K28Z033.datum533.root
    80948 80949 80950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum531 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum531 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum531 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum532 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum532 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum532 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum533 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum533 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum533 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147173) =
      [(80948, 2), (80949, 2), (80950, 2)])

/-- Fully split scalar CSR row 147174, above 1034513. -/
theorem row_147174 : ordinaryPi (FullData.A.row (147174 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1034513) := ⟨Elkies28.K28Z033.datum537.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147174 : Fin 149155) 1034513
    Elkies28.K28Z033.datum537.translatedRoot Elkies28.K28Z033.datum538.translatedRoot Elkies28.K28Z033.datum539.translatedRoot
    Elkies28.K28Z033.datum537.exponent Elkies28.K28Z033.datum538.exponent Elkies28.K28Z033.datum539.exponent
    Elkies28.K28Z033.datum537.root Elkies28.K28Z033.datum538.root Elkies28.K28Z033.datum539.root
    80954 80955 80956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum537 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum537 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum537 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum538 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum538 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum538 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum539 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum539 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum539 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147174) =
      [(80954, 2), (80955, 2), (80956, 2)])

/-- Fully split scalar CSR row 147175, above 1034791. -/
theorem row_147175 : ordinaryPi (FullData.A.row (147175 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1034791) := ⟨Elkies28.K28Z033.datum552.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147175 : Fin 149155) 1034791
    Elkies28.K28Z033.datum552.translatedRoot Elkies28.K28Z033.datum553.translatedRoot Elkies28.K28Z033.datum554.translatedRoot
    Elkies28.K28Z033.datum552.exponent Elkies28.K28Z033.datum553.exponent Elkies28.K28Z033.datum554.exponent
    Elkies28.K28Z033.datum552.root Elkies28.K28Z033.datum553.root Elkies28.K28Z033.datum554.root
    80969 80970 80971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum552 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum552 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum552 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum553 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum553 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum553 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum554 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum554 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum554 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147175) =
      [(80969, 2), (80970, 2), (80971, 2)])

/-- Fully split scalar CSR row 147176, above 1034867. -/
theorem row_147176 : ordinaryPi (FullData.A.row (147176 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1034867) := ⟨Elkies28.K28Z033.datum560.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147176 : Fin 149155) 1034867
    Elkies28.K28Z033.datum560.translatedRoot Elkies28.K28Z033.datum561.translatedRoot Elkies28.K28Z033.datum562.translatedRoot
    Elkies28.K28Z033.datum560.exponent Elkies28.K28Z033.datum561.exponent Elkies28.K28Z033.datum562.exponent
    Elkies28.K28Z033.datum560.root Elkies28.K28Z033.datum561.root Elkies28.K28Z033.datum562.root
    80977 80978 80979
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum560 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum560 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum560 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum561 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum561 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum561 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum562 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum562 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum562 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80979, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147176) =
      [(80977, 2), (80978, 2), (80979, 2)])

/-- Fully split scalar CSR row 147177, above 1035007. -/
theorem row_147177 : ordinaryPi (FullData.A.row (147177 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1035007) := ⟨Elkies28.K28Z033.datum567.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147177 : Fin 149155) 1035007
    Elkies28.K28Z033.datum567.translatedRoot Elkies28.K28Z033.datum568.translatedRoot Elkies28.K28Z033.datum569.translatedRoot
    Elkies28.K28Z033.datum567.exponent Elkies28.K28Z033.datum568.exponent Elkies28.K28Z033.datum569.exponent
    Elkies28.K28Z033.datum567.root Elkies28.K28Z033.datum568.root Elkies28.K28Z033.datum569.root
    80984 80985 80986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum567 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum567 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum567 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum568 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum568 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum568 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum569 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum569 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum569 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147177) =
      [(80984, 2), (80985, 2), (80986, 2)])

/-- Fully split scalar CSR row 147178, above 1035107. -/
theorem row_147178 : ordinaryPi (FullData.A.row (147178 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1035107) := ⟨Elkies28.K28Z033.datum574.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147178 : Fin 149155) 1035107
    Elkies28.K28Z033.datum574.translatedRoot Elkies28.K28Z033.datum575.translatedRoot Elkies28.K28Z033.datum576.translatedRoot
    Elkies28.K28Z033.datum574.exponent Elkies28.K28Z033.datum575.exponent Elkies28.K28Z033.datum576.exponent
    Elkies28.K28Z033.datum574.root Elkies28.K28Z033.datum575.root Elkies28.K28Z033.datum576.root
    80991 80992 80993
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum574 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum574 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum574 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum574 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum574 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum575 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum575 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum575 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum576 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum576 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum576 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80993, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147178) =
      [(80991, 2), (80992, 2), (80993, 2)])

/-- Fully split scalar CSR row 147179, above 1035211. -/
theorem row_147179 : ordinaryPi (FullData.A.row (147179 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1035211) := ⟨Elkies28.K28Z033.datum582.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147179 : Fin 149155) 1035211
    Elkies28.K28Z033.datum582.translatedRoot Elkies28.K28Z033.datum583.translatedRoot Elkies28.K28Z033.datum584.translatedRoot
    Elkies28.K28Z033.datum582.exponent Elkies28.K28Z033.datum583.exponent Elkies28.K28Z033.datum584.exponent
    Elkies28.K28Z033.datum582.root Elkies28.K28Z033.datum583.root Elkies28.K28Z033.datum584.root
    80999 81000 81001
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum582 ∈ Elkies28.K28C404.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum582 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum582 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum583 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum583 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum583 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum584 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum584 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum584 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81001, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147179) =
      [(80999, 2), (81000, 2), (81001, 2)])

/-- Fully split scalar CSR row 147180, above 1035263. -/
theorem row_147180 : ordinaryPi (FullData.A.row (147180 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1035263) := ⟨Elkies28.K28Z033.datum588.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147180 : Fin 149155) 1035263
    Elkies28.K28Z033.datum588.translatedRoot Elkies28.K28Z033.datum589.translatedRoot Elkies28.K28Z033.datum590.translatedRoot
    Elkies28.K28Z033.datum588.exponent Elkies28.K28Z033.datum589.exponent Elkies28.K28Z033.datum590.exponent
    Elkies28.K28Z033.datum588.root Elkies28.K28Z033.datum589.root Elkies28.K28Z033.datum590.root
    81005 81006 81007
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum588 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum588 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum588 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum589 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum589 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum589 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum590 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum590 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum590 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81007, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147180) =
      [(81005, 2), (81006, 2), (81007, 2)])

/-- Fully split scalar CSR row 147181, above 1035547. -/
theorem row_147181 : ordinaryPi (FullData.A.row (147181 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1035547) := ⟨Elkies28.K28Z033.datum602.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147181 : Fin 149155) 1035547
    Elkies28.K28Z033.datum602.translatedRoot Elkies28.K28Z033.datum603.translatedRoot Elkies28.K28Z033.datum604.translatedRoot
    Elkies28.K28Z033.datum602.exponent Elkies28.K28Z033.datum603.exponent Elkies28.K28Z033.datum604.exponent
    Elkies28.K28Z033.datum602.root Elkies28.K28Z033.datum603.root Elkies28.K28Z033.datum604.root
    81019 81020 81021
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum602 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum602 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum602 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum603 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum603 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum603 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum604 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum604 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum604 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81021, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147181) =
      [(81019, 2), (81020, 2), (81021, 2)])

/-- Fully split scalar CSR row 147182, above 1035659. -/
theorem row_147182 : ordinaryPi (FullData.A.row (147182 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1035659) := ⟨Elkies28.K28Z033.datum609.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147182 : Fin 149155) 1035659
    Elkies28.K28Z033.datum609.translatedRoot Elkies28.K28Z033.datum610.translatedRoot Elkies28.K28Z033.datum611.translatedRoot
    Elkies28.K28Z033.datum609.exponent Elkies28.K28Z033.datum610.exponent Elkies28.K28Z033.datum611.exponent
    Elkies28.K28Z033.datum609.root Elkies28.K28Z033.datum610.root Elkies28.K28Z033.datum611.root
    81026 81027 81028
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum609 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum609 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum609 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum610 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum610 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum610 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum611 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum611 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum611 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81028, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147182) =
      [(81026, 2), (81027, 2), (81028, 2)])

/-- Fully split scalar CSR row 147183, above 1035733. -/
theorem row_147183 : ordinaryPi (FullData.A.row (147183 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1035733) := ⟨Elkies28.K28Z033.datum613.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147183 : Fin 149155) 1035733
    Elkies28.K28Z033.datum613.translatedRoot Elkies28.K28Z033.datum614.translatedRoot Elkies28.K28Z033.datum615.translatedRoot
    Elkies28.K28Z033.datum613.exponent Elkies28.K28Z033.datum614.exponent Elkies28.K28Z033.datum615.exponent
    Elkies28.K28Z033.datum613.root Elkies28.K28Z033.datum614.root Elkies28.K28Z033.datum615.root
    81030 81031 81032
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum613 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum613 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum613 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum613 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum613 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum614 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum614 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum614 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum614 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum614 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum615 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum615 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum615 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81032, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147183) =
      [(81030, 2), (81031, 2), (81032, 2)])

/-- Fully split scalar CSR row 147184, above 1035743. -/
theorem row_147184 : ordinaryPi (FullData.A.row (147184 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1035743) := ⟨Elkies28.K28Z033.datum616.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147184 : Fin 149155) 1035743
    Elkies28.K28Z033.datum616.translatedRoot Elkies28.K28Z033.datum617.translatedRoot Elkies28.K28Z033.datum618.translatedRoot
    Elkies28.K28Z033.datum616.exponent Elkies28.K28Z033.datum617.exponent Elkies28.K28Z033.datum618.exponent
    Elkies28.K28Z033.datum616.root Elkies28.K28Z033.datum617.root Elkies28.K28Z033.datum618.root
    81033 81034 81035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum616 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum616 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum616 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum617 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum617 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum617 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum618 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum618 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum618 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147184) =
      [(81033, 2), (81034, 2), (81035, 2)])

/-- Fully split scalar CSR row 147185, above 1035761. -/
theorem row_147185 : ordinaryPi (FullData.A.row (147185 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1035761) := ⟨Elkies28.K28Z033.datum619.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147185 : Fin 149155) 1035761
    Elkies28.K28Z033.datum619.translatedRoot Elkies28.K28Z033.datum620.translatedRoot Elkies28.K28Z033.datum621.translatedRoot
    Elkies28.K28Z033.datum619.exponent Elkies28.K28Z033.datum620.exponent Elkies28.K28Z033.datum621.exponent
    Elkies28.K28Z033.datum619.root Elkies28.K28Z033.datum620.root Elkies28.K28Z033.datum621.root
    81036 81037 81038
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum619 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum619 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum619 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum620 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum620 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum620 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum621 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum621 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum621 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81038, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147185) =
      [(81036, 2), (81037, 2), (81038, 2)])

/-- Fully split scalar CSR row 147186, above 1035829. -/
theorem row_147186 : ordinaryPi (FullData.A.row (147186 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1035829) := ⟨Elkies28.K28Z033.datum624.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147186 : Fin 149155) 1035829
    Elkies28.K28Z033.datum624.translatedRoot Elkies28.K28Z033.datum625.translatedRoot Elkies28.K28Z033.datum626.translatedRoot
    Elkies28.K28Z033.datum624.exponent Elkies28.K28Z033.datum625.exponent Elkies28.K28Z033.datum626.exponent
    Elkies28.K28Z033.datum624.root Elkies28.K28Z033.datum625.root Elkies28.K28Z033.datum626.root
    81041 81042 81043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum624 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum624 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum624 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum625 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum625 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum625 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum626 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum626 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum626 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147186) =
      [(81041, 2), (81042, 2), (81043, 2)])

/-- Fully split scalar CSR row 147187, above 1035893. -/
theorem row_147187 : ordinaryPi (FullData.A.row (147187 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1035893) := ⟨Elkies28.K28Z033.datum628.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147187 : Fin 149155) 1035893
    Elkies28.K28Z033.datum628.translatedRoot Elkies28.K28Z033.datum629.translatedRoot Elkies28.K28Z033.datum630.translatedRoot
    Elkies28.K28Z033.datum628.exponent Elkies28.K28Z033.datum629.exponent Elkies28.K28Z033.datum630.exponent
    Elkies28.K28Z033.datum628.root Elkies28.K28Z033.datum629.root Elkies28.K28Z033.datum630.root
    81045 81046 81047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum628 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum628 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum628 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum629 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum629 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum629 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum630 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum630 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum630 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147187) =
      [(81045, 2), (81046, 2), (81047, 2)])

/-- Fully split scalar CSR row 147188, above 1035953. -/
theorem row_147188 : ordinaryPi (FullData.A.row (147188 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1035953) := ⟨Elkies28.K28Z033.datum631.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147188 : Fin 149155) 1035953
    Elkies28.K28Z033.datum631.translatedRoot Elkies28.K28Z033.datum632.translatedRoot Elkies28.K28Z033.datum633.translatedRoot
    Elkies28.K28Z033.datum631.exponent Elkies28.K28Z033.datum632.exponent Elkies28.K28Z033.datum633.exponent
    Elkies28.K28Z033.datum631.root Elkies28.K28Z033.datum632.root Elkies28.K28Z033.datum633.root
    81048 81049 81050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum631 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum631 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum631 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum632 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum632 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum632 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum633 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum633 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum633 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147188) =
      [(81048, 2), (81049, 2), (81050, 2)])

/-- Fully split scalar CSR row 147189, above 1035959. -/
theorem row_147189 : ordinaryPi (FullData.A.row (147189 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1035959) := ⟨Elkies28.K28Z033.datum634.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147189 : Fin 149155) 1035959
    Elkies28.K28Z033.datum634.translatedRoot Elkies28.K28Z033.datum635.translatedRoot Elkies28.K28Z033.datum636.translatedRoot
    Elkies28.K28Z033.datum634.exponent Elkies28.K28Z033.datum635.exponent Elkies28.K28Z033.datum636.exponent
    Elkies28.K28Z033.datum634.root Elkies28.K28Z033.datum635.root Elkies28.K28Z033.datum636.root
    81051 81052 81053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum634 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum634 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum634 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum635 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum635 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum635 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum636 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum636 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum636 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147189) =
      [(81051, 2), (81052, 2), (81053, 2)])

/-- Fully split scalar CSR row 147190, above 1036067. -/
theorem row_147190 : ordinaryPi (FullData.A.row (147190 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036067) := ⟨Elkies28.K28Z033.datum640.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147190 : Fin 149155) 1036067
    Elkies28.K28Z033.datum640.translatedRoot Elkies28.K28Z033.datum641.translatedRoot Elkies28.K28Z033.datum642.translatedRoot
    Elkies28.K28Z033.datum640.exponent Elkies28.K28Z033.datum641.exponent Elkies28.K28Z033.datum642.exponent
    Elkies28.K28Z033.datum640.root Elkies28.K28Z033.datum641.root Elkies28.K28Z033.datum642.root
    81057 81058 81059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum640 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum640 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum640 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum641 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum641 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum641 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum642 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum642 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum642 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147190) =
      [(81057, 2), (81058, 2), (81059, 2)])

/-- Fully split scalar CSR row 147191, above 1036129. -/
theorem row_147191 : ordinaryPi (FullData.A.row (147191 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036129) := ⟨Elkies28.K28Z033.datum646.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147191 : Fin 149155) 1036129
    Elkies28.K28Z033.datum646.translatedRoot Elkies28.K28Z033.datum647.translatedRoot Elkies28.K28Z033.datum648.translatedRoot
    Elkies28.K28Z033.datum646.exponent Elkies28.K28Z033.datum647.exponent Elkies28.K28Z033.datum648.exponent
    Elkies28.K28Z033.datum646.root Elkies28.K28Z033.datum647.root Elkies28.K28Z033.datum648.root
    81063 81064 81065
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum646 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum646 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum646 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum647 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum647 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum647 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum648 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum648 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum648 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81065, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147191) =
      [(81063, 2), (81064, 2), (81065, 2)])

/-- Fully split scalar CSR row 147192, above 1036183. -/
theorem row_147192 : ordinaryPi (FullData.A.row (147192 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036183) := ⟨Elkies28.K28Z033.datum649.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147192 : Fin 149155) 1036183
    Elkies28.K28Z033.datum649.translatedRoot Elkies28.K28Z033.datum650.translatedRoot Elkies28.K28Z033.datum651.translatedRoot
    Elkies28.K28Z033.datum649.exponent Elkies28.K28Z033.datum650.exponent Elkies28.K28Z033.datum651.exponent
    Elkies28.K28Z033.datum649.root Elkies28.K28Z033.datum650.root Elkies28.K28Z033.datum651.root
    81066 81067 81068
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum649 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum649 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum649 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum650 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum650 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum650 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum651 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum651 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum651 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81068, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147192) =
      [(81066, 2), (81067, 2), (81068, 2)])

/-- Fully split scalar CSR row 147193, above 1036247. -/
theorem row_147193 : ordinaryPi (FullData.A.row (147193 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036247) := ⟨Elkies28.K28Z033.datum652.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147193 : Fin 149155) 1036247
    Elkies28.K28Z033.datum652.translatedRoot Elkies28.K28Z033.datum653.translatedRoot Elkies28.K28Z033.datum654.translatedRoot
    Elkies28.K28Z033.datum652.exponent Elkies28.K28Z033.datum653.exponent Elkies28.K28Z033.datum654.exponent
    Elkies28.K28Z033.datum652.root Elkies28.K28Z033.datum653.root Elkies28.K28Z033.datum654.root
    81069 81070 81071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum652 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum652 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum652 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum653 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum653 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum653 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum654 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum654 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum654 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147193) =
      [(81069, 2), (81070, 2), (81071, 2)])

/-- Fully split scalar CSR row 147194, above 1036319. -/
theorem row_147194 : ordinaryPi (FullData.A.row (147194 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036319) := ⟨Elkies28.K28Z033.datum660.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147194 : Fin 149155) 1036319
    Elkies28.K28Z033.datum660.translatedRoot Elkies28.K28Z033.datum661.translatedRoot Elkies28.K28Z033.datum662.translatedRoot
    Elkies28.K28Z033.datum660.exponent Elkies28.K28Z033.datum661.exponent Elkies28.K28Z033.datum662.exponent
    Elkies28.K28Z033.datum660.root Elkies28.K28Z033.datum661.root Elkies28.K28Z033.datum662.root
    81077 81078 81079
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum660 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum660 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum660 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum661 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum661 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum661 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum662 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum662 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum662 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81079, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147194) =
      [(81077, 2), (81078, 2), (81079, 2)])

/-- Fully split scalar CSR row 147195, above 1036411. -/
theorem row_147195 : ordinaryPi (FullData.A.row (147195 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036411) := ⟨Elkies28.K28Z033.datum669.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147195 : Fin 149155) 1036411
    Elkies28.K28Z033.datum669.translatedRoot Elkies28.K28Z033.datum670.translatedRoot Elkies28.K28Z033.datum671.translatedRoot
    Elkies28.K28Z033.datum669.exponent Elkies28.K28Z033.datum670.exponent Elkies28.K28Z033.datum671.exponent
    Elkies28.K28Z033.datum669.root Elkies28.K28Z033.datum670.root Elkies28.K28Z033.datum671.root
    81086 81087 81088
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum669 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum669 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum669 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum670 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum670 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum670 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum671 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum671 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum671 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81088, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147195) =
      [(81086, 2), (81087, 2), (81088, 2)])

/-- Fully split scalar CSR row 147196, above 1036613. -/
theorem row_147196 : ordinaryPi (FullData.A.row (147196 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036613) := ⟨Elkies28.K28Z033.datum677.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147196 : Fin 149155) 1036613
    Elkies28.K28Z033.datum677.translatedRoot Elkies28.K28Z033.datum678.translatedRoot Elkies28.K28Z033.datum679.translatedRoot
    Elkies28.K28Z033.datum677.exponent Elkies28.K28Z033.datum678.exponent Elkies28.K28Z033.datum679.exponent
    Elkies28.K28Z033.datum677.root Elkies28.K28Z033.datum678.root Elkies28.K28Z033.datum679.root
    81094 81095 81096
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum677 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum677 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum677 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum678 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum678 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum678 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum679 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum679 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum679 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81096, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147196) =
      [(81094, 2), (81095, 2), (81096, 2)])

/-- Fully split scalar CSR row 147197, above 1036619. -/
theorem row_147197 : ordinaryPi (FullData.A.row (147197 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036619) := ⟨Elkies28.K28Z033.datum680.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147197 : Fin 149155) 1036619
    Elkies28.K28Z033.datum680.translatedRoot Elkies28.K28Z033.datum681.translatedRoot Elkies28.K28Z033.datum682.translatedRoot
    Elkies28.K28Z033.datum680.exponent Elkies28.K28Z033.datum681.exponent Elkies28.K28Z033.datum682.exponent
    Elkies28.K28Z033.datum680.root Elkies28.K28Z033.datum681.root Elkies28.K28Z033.datum682.root
    81097 81098 81099
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum680 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum680 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum680 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum681 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum681 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum681 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum682 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum682 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum682 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81099, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147197) =
      [(81097, 2), (81098, 2), (81099, 2)])

/-- Fully split scalar CSR row 147198, above 1036669. -/
theorem row_147198 : ordinaryPi (FullData.A.row (147198 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036669) := ⟨Elkies28.K28Z033.datum685.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147198 : Fin 149155) 1036669
    Elkies28.K28Z033.datum685.translatedRoot Elkies28.K28Z033.datum686.translatedRoot Elkies28.K28Z033.datum687.translatedRoot
    Elkies28.K28Z033.datum685.exponent Elkies28.K28Z033.datum686.exponent Elkies28.K28Z033.datum687.exponent
    Elkies28.K28Z033.datum685.root Elkies28.K28Z033.datum686.root Elkies28.K28Z033.datum687.root
    81102 81103 81104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum685 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum685 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum685 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum686 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum686 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum686 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum687 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum687 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum687 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147198) =
      [(81102, 2), (81103, 2), (81104, 2)])

/-- Fully split scalar CSR row 147199, above 1036681. -/
theorem row_147199 : ordinaryPi (FullData.A.row (147199 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036681) := ⟨Elkies28.K28Z033.datum688.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147199 : Fin 149155) 1036681
    Elkies28.K28Z033.datum688.translatedRoot Elkies28.K28Z033.datum689.translatedRoot Elkies28.K28Z033.datum690.translatedRoot
    Elkies28.K28Z033.datum688.exponent Elkies28.K28Z033.datum689.exponent Elkies28.K28Z033.datum690.exponent
    Elkies28.K28Z033.datum688.root Elkies28.K28Z033.datum689.root Elkies28.K28Z033.datum690.root
    81105 81106 81107
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum688 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum688 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum688 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum689 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum689 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum689 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum690 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum690 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum690 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81107, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147199) =
      [(81105, 2), (81106, 2), (81107, 2)])

/-- Fully split scalar CSR row 147200, above 1036747. -/
theorem row_147200 : ordinaryPi (FullData.A.row (147200 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036747) := ⟨Elkies28.K28Z033.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147200 : Fin 149155) 1036747
    Elkies28.K28Z033.datum692.translatedRoot Elkies28.K28Z033.datum693.translatedRoot Elkies28.K28Z033.datum694.translatedRoot
    Elkies28.K28Z033.datum692.exponent Elkies28.K28Z033.datum693.exponent Elkies28.K28Z033.datum694.exponent
    Elkies28.K28Z033.datum692.root Elkies28.K28Z033.datum693.root Elkies28.K28Z033.datum694.root
    81109 81110 81111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum692 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum692 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum692 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum693 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum693 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum693 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum694 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum694 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum694 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147200) =
      [(81109, 2), (81110, 2), (81111, 2)])

/-- Fully split scalar CSR row 147201, above 1036799. -/
theorem row_147201 : ordinaryPi (FullData.A.row (147201 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036799) := ⟨Elkies28.K28Z033.datum699.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147201 : Fin 149155) 1036799
    Elkies28.K28Z033.datum699.translatedRoot Elkies28.K28Z033.datum700.translatedRoot Elkies28.K28Z033.datum701.translatedRoot
    Elkies28.K28Z033.datum699.exponent Elkies28.K28Z033.datum700.exponent Elkies28.K28Z033.datum701.exponent
    Elkies28.K28Z033.datum699.root Elkies28.K28Z033.datum700.root Elkies28.K28Z033.datum701.root
    81116 81117 81118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum699 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum699 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum699 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum700 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum700 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum700 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum701 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum701 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum701 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147201) =
      [(81116, 2), (81117, 2), (81118, 2)])

/-- Fully split scalar CSR row 147202, above 1036829. -/
theorem row_147202 : ordinaryPi (FullData.A.row (147202 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036829) := ⟨Elkies28.K28Z033.datum702.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147202 : Fin 149155) 1036829
    Elkies28.K28Z033.datum702.translatedRoot Elkies28.K28Z033.datum703.translatedRoot Elkies28.K28Z033.datum704.translatedRoot
    Elkies28.K28Z033.datum702.exponent Elkies28.K28Z033.datum703.exponent Elkies28.K28Z033.datum704.exponent
    Elkies28.K28Z033.datum702.root Elkies28.K28Z033.datum703.root Elkies28.K28Z033.datum704.root
    81119 81120 81121
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum702 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum702 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum702 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum703 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum703 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum703 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum704 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum704 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum704 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81121, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147202) =
      [(81119, 2), (81120, 2), (81121, 2)])

/-- Fully split scalar CSR row 147203, above 1036831. -/
theorem row_147203 : ordinaryPi (FullData.A.row (147203 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036831) := ⟨Elkies28.K28Z033.datum705.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147203 : Fin 149155) 1036831
    Elkies28.K28Z033.datum705.translatedRoot Elkies28.K28Z033.datum706.translatedRoot Elkies28.K28Z033.datum707.translatedRoot
    Elkies28.K28Z033.datum705.exponent Elkies28.K28Z033.datum706.exponent Elkies28.K28Z033.datum707.exponent
    Elkies28.K28Z033.datum705.root Elkies28.K28Z033.datum706.root Elkies28.K28Z033.datum707.root
    81122 81123 81124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum705 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum705 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum705 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum706 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum706 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum706 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum707 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum707 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum707 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147203) =
      [(81122, 2), (81123, 2), (81124, 2)])

/-- Fully split scalar CSR row 147204, above 1036951. -/
theorem row_147204 : ordinaryPi (FullData.A.row (147204 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036951) := ⟨Elkies28.K28Z033.datum714.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147204 : Fin 149155) 1036951
    Elkies28.K28Z033.datum714.translatedRoot Elkies28.K28Z033.datum715.translatedRoot Elkies28.K28Z033.datum716.translatedRoot
    Elkies28.K28Z033.datum714.exponent Elkies28.K28Z033.datum715.exponent Elkies28.K28Z033.datum716.exponent
    Elkies28.K28Z033.datum714.root Elkies28.K28Z033.datum715.root Elkies28.K28Z033.datum716.root
    81131 81132 81133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum714 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum714 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum714 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum715 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum715 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum715 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum716 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum716 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum716 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147204) =
      [(81131, 2), (81132, 2), (81133, 2)])

/-- Fully split scalar CSR row 147205, above 1036991. -/
theorem row_147205 : ordinaryPi (FullData.A.row (147205 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1036991) := ⟨Elkies28.K28Z033.datum719.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147205 : Fin 149155) 1036991
    Elkies28.K28Z033.datum719.translatedRoot Elkies28.K28Z033.datum720.translatedRoot Elkies28.K28Z033.datum721.translatedRoot
    Elkies28.K28Z033.datum719.exponent Elkies28.K28Z033.datum720.exponent Elkies28.K28Z033.datum721.exponent
    Elkies28.K28Z033.datum719.root Elkies28.K28Z033.datum720.root Elkies28.K28Z033.datum721.root
    81136 81137 81138
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum719 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum719 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum719 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum720 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum720 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum720 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum721 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum721 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum721 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81138, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147205) =
      [(81136, 2), (81137, 2), (81138, 2)])

/-- Fully split scalar CSR row 147206, above 1037089. -/
theorem row_147206 : ordinaryPi (FullData.A.row (147206 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1037089) := ⟨Elkies28.K28Z033.datum725.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147206 : Fin 149155) 1037089
    Elkies28.K28Z033.datum725.translatedRoot Elkies28.K28Z033.datum726.translatedRoot Elkies28.K28Z033.datum727.translatedRoot
    Elkies28.K28Z033.datum725.exponent Elkies28.K28Z033.datum726.exponent Elkies28.K28Z033.datum727.exponent
    Elkies28.K28Z033.datum725.root Elkies28.K28Z033.datum726.root Elkies28.K28Z033.datum727.root
    81142 81143 81144
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum725 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum725 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum725 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum726 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum726 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum726 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum727 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum727 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum727 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81144, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147206) =
      [(81142, 2), (81143, 2), (81144, 2)])

/-- Fully split scalar CSR row 147207, above 1037329. -/
theorem row_147207 : ordinaryPi (FullData.A.row (147207 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1037329) := ⟨Elkies28.K28Z033.datum736.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147207 : Fin 149155) 1037329
    Elkies28.K28Z033.datum736.translatedRoot Elkies28.K28Z033.datum737.translatedRoot Elkies28.K28Z033.datum738.translatedRoot
    Elkies28.K28Z033.datum736.exponent Elkies28.K28Z033.datum737.exponent Elkies28.K28Z033.datum738.exponent
    Elkies28.K28Z033.datum736.root Elkies28.K28Z033.datum737.root Elkies28.K28Z033.datum738.root
    81153 81154 81155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum736 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum736 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum736 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum737 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum737 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum737 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum738 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum738 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum738 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147207) =
      [(81153, 2), (81154, 2), (81155, 2)])

/-- Fully split scalar CSR row 147208, above 1037447. -/
theorem row_147208 : ordinaryPi (FullData.A.row (147208 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1037447) := ⟨Elkies28.K28Z033.datum742.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147208 : Fin 149155) 1037447
    Elkies28.K28Z033.datum742.translatedRoot Elkies28.K28Z033.datum743.translatedRoot Elkies28.K28Z033.datum744.translatedRoot
    Elkies28.K28Z033.datum742.exponent Elkies28.K28Z033.datum743.exponent Elkies28.K28Z033.datum744.exponent
    Elkies28.K28Z033.datum742.root Elkies28.K28Z033.datum743.root Elkies28.K28Z033.datum744.root
    81159 81160 81161
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum742 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum742 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum742 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum743 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum743 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum743 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum744 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum744 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum744 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81161, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147208) =
      [(81159, 2), (81160, 2), (81161, 2)])

/-- Fully split scalar CSR row 147209, above 1037627. -/
theorem row_147209 : ordinaryPi (FullData.A.row (147209 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1037627) := ⟨Elkies28.K28Z033.datum752.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147209 : Fin 149155) 1037627
    Elkies28.K28Z033.datum752.translatedRoot Elkies28.K28Z033.datum753.translatedRoot Elkies28.K28Z033.datum754.translatedRoot
    Elkies28.K28Z033.datum752.exponent Elkies28.K28Z033.datum753.exponent Elkies28.K28Z033.datum754.exponent
    Elkies28.K28Z033.datum752.root Elkies28.K28Z033.datum753.root Elkies28.K28Z033.datum754.root
    81169 81170 81171
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum752 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum752 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum752 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum753 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum753 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum753 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum754 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum754 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum754 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81171, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147209) =
      [(81169, 2), (81170, 2), (81171, 2)])

/-- Fully split scalar CSR row 147210, above 1037657. -/
theorem row_147210 : ordinaryPi (FullData.A.row (147210 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1037657) := ⟨Elkies28.K28Z033.datum756.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147210 : Fin 149155) 1037657
    Elkies28.K28Z033.datum756.translatedRoot Elkies28.K28Z033.datum757.translatedRoot Elkies28.K28Z033.datum758.translatedRoot
    Elkies28.K28Z033.datum756.exponent Elkies28.K28Z033.datum757.exponent Elkies28.K28Z033.datum758.exponent
    Elkies28.K28Z033.datum756.root Elkies28.K28Z033.datum757.root Elkies28.K28Z033.datum758.root
    81173 81174 81175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum756 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum756 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum756 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum757 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum757 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum757 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum758 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum758 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum758 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147210) =
      [(81173, 2), (81174, 2), (81175, 2)])

/-- Fully split scalar CSR row 147211, above 1037873. -/
theorem row_147211 : ordinaryPi (FullData.A.row (147211 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1037873) := ⟨Elkies28.K28Z033.datum765.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147211 : Fin 149155) 1037873
    Elkies28.K28Z033.datum765.translatedRoot Elkies28.K28Z033.datum766.translatedRoot Elkies28.K28Z033.datum767.translatedRoot
    Elkies28.K28Z033.datum765.exponent Elkies28.K28Z033.datum766.exponent Elkies28.K28Z033.datum767.exponent
    Elkies28.K28Z033.datum765.root Elkies28.K28Z033.datum766.root Elkies28.K28Z033.datum767.root
    81182 81183 81184
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum765 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum765 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum765 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum766 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum766 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum766 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum767 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum767 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum767 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81184, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147211) =
      [(81182, 2), (81183, 2), (81184, 2)])

/-- Fully split scalar CSR row 147212, above 1037941. -/
theorem row_147212 : ordinaryPi (FullData.A.row (147212 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1037941) := ⟨Elkies28.K28Z033.datum772.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147212 : Fin 149155) 1037941
    Elkies28.K28Z033.datum772.translatedRoot Elkies28.K28Z033.datum773.translatedRoot Elkies28.K28Z033.datum774.translatedRoot
    Elkies28.K28Z033.datum772.exponent Elkies28.K28Z033.datum773.exponent Elkies28.K28Z033.datum774.exponent
    Elkies28.K28Z033.datum772.root Elkies28.K28Z033.datum773.root Elkies28.K28Z033.datum774.root
    81189 81190 81191
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum772 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum772 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum772 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum773 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum773 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum773 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum774 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum774 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum774 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81191, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147212) =
      [(81189, 2), (81190, 2), (81191, 2)])

/-- Fully split scalar CSR row 147213, above 1037983. -/
theorem row_147213 : ordinaryPi (FullData.A.row (147213 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1037983) := ⟨Elkies28.K28Z033.datum777.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147213 : Fin 149155) 1037983
    Elkies28.K28Z033.datum777.translatedRoot Elkies28.K28Z033.datum778.translatedRoot Elkies28.K28Z033.datum779.translatedRoot
    Elkies28.K28Z033.datum777.exponent Elkies28.K28Z033.datum778.exponent Elkies28.K28Z033.datum779.exponent
    Elkies28.K28Z033.datum777.root Elkies28.K28Z033.datum778.root Elkies28.K28Z033.datum779.root
    81194 81195 81196
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum777 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum777 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum777 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum778 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum778 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum778 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum779 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum779 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum779 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81196, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147213) =
      [(81194, 2), (81195, 2), (81196, 2)])

/-- Fully split scalar CSR row 147214, above 1038029. -/
theorem row_147214 : ordinaryPi (FullData.A.row (147214 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1038029) := ⟨Elkies28.K28Z033.datum780.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147214 : Fin 149155) 1038029
    Elkies28.K28Z033.datum780.translatedRoot Elkies28.K28Z033.datum781.translatedRoot Elkies28.K28Z033.datum782.translatedRoot
    Elkies28.K28Z033.datum780.exponent Elkies28.K28Z033.datum781.exponent Elkies28.K28Z033.datum782.exponent
    Elkies28.K28Z033.datum780.root Elkies28.K28Z033.datum781.root Elkies28.K28Z033.datum782.root
    81197 81198 81199
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum780 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum780 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum780 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum781 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum781 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum781 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum782 ∈ Elkies28.K28C405.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum782 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum782 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81199, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147214) =
      [(81197, 2), (81198, 2), (81199, 2)])

/-- Fully split scalar CSR row 147215, above 1038047. -/
theorem row_147215 : ordinaryPi (FullData.A.row (147215 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1038047) := ⟨Elkies28.K28Z033.datum783.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147215 : Fin 149155) 1038047
    Elkies28.K28Z033.datum783.translatedRoot Elkies28.K28Z033.datum784.translatedRoot Elkies28.K28Z033.datum785.translatedRoot
    Elkies28.K28Z033.datum783.exponent Elkies28.K28Z033.datum784.exponent Elkies28.K28Z033.datum785.exponent
    Elkies28.K28Z033.datum783.root Elkies28.K28Z033.datum784.root Elkies28.K28Z033.datum785.root
    81200 81201 81202
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum783 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum783 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum783 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum784 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum784 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum784 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum785 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum785 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum785 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81202, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147215) =
      [(81200, 2), (81201, 2), (81202, 2)])

/-- Fully split scalar CSR row 147216, above 1038157. -/
theorem row_147216 : ordinaryPi (FullData.A.row (147216 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1038157) := ⟨Elkies28.K28Z033.datum789.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147216 : Fin 149155) 1038157
    Elkies28.K28Z033.datum789.translatedRoot Elkies28.K28Z033.datum790.translatedRoot Elkies28.K28Z033.datum791.translatedRoot
    Elkies28.K28Z033.datum789.exponent Elkies28.K28Z033.datum790.exponent Elkies28.K28Z033.datum791.exponent
    Elkies28.K28Z033.datum789.root Elkies28.K28Z033.datum790.root Elkies28.K28Z033.datum791.root
    81206 81207 81208
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum789 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum789 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum789 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum790 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum790 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum790 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum791 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum791 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum791 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81208, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147216) =
      [(81206, 2), (81207, 2), (81208, 2)])

/-- Fully split scalar CSR row 147217, above 1038199. -/
theorem row_147217 : ordinaryPi (FullData.A.row (147217 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1038199) := ⟨Elkies28.K28Z033.datum793.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147217 : Fin 149155) 1038199
    Elkies28.K28Z033.datum793.translatedRoot Elkies28.K28Z033.datum794.translatedRoot Elkies28.K28Z033.datum795.translatedRoot
    Elkies28.K28Z033.datum793.exponent Elkies28.K28Z033.datum794.exponent Elkies28.K28Z033.datum795.exponent
    Elkies28.K28Z033.datum793.root Elkies28.K28Z033.datum794.root Elkies28.K28Z033.datum795.root
    81210 81211 81212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum793 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum793 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum793 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum794 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum794 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum794 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum795 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum795 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum795 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147217) =
      [(81210, 2), (81211, 2), (81212, 2)])

/-- Fully split scalar CSR row 147218, above 1038211. -/
theorem row_147218 : ordinaryPi (FullData.A.row (147218 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1038211) := ⟨Elkies28.K28Z033.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147218 : Fin 149155) 1038211
    Elkies28.K28Z033.datum796.translatedRoot Elkies28.K28Z033.datum797.translatedRoot Elkies28.K28Z033.datum798.translatedRoot
    Elkies28.K28Z033.datum796.exponent Elkies28.K28Z033.datum797.exponent Elkies28.K28Z033.datum798.exponent
    Elkies28.K28Z033.datum796.root Elkies28.K28Z033.datum797.root Elkies28.K28Z033.datum798.root
    81213 81214 81215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum796 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum796 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum796 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum797 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum797 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum797 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum798 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum798 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum798 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147218) =
      [(81213, 2), (81214, 2), (81215, 2)])

/-- Fully split scalar CSR row 147219, above 1038253. -/
theorem row_147219 : ordinaryPi (FullData.A.row (147219 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1038253) := ⟨Elkies28.K28Z033.datum800.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147219 : Fin 149155) 1038253
    Elkies28.K28Z033.datum800.translatedRoot Elkies28.K28Z033.datum801.translatedRoot Elkies28.K28Z033.datum802.translatedRoot
    Elkies28.K28Z033.datum800.exponent Elkies28.K28Z033.datum801.exponent Elkies28.K28Z033.datum802.exponent
    Elkies28.K28Z033.datum800.root Elkies28.K28Z033.datum801.root Elkies28.K28Z033.datum802.root
    81217 81218 81219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum800 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum800 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum800 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum801 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum801 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum801 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum802 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum802 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum802 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147219) =
      [(81217, 2), (81218, 2), (81219, 2)])

/-- Fully split scalar CSR row 147220, above 1038383. -/
theorem row_147220 : ordinaryPi (FullData.A.row (147220 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1038383) := ⟨Elkies28.K28Z033.datum806.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147220 : Fin 149155) 1038383
    Elkies28.K28Z033.datum806.translatedRoot Elkies28.K28Z033.datum807.translatedRoot Elkies28.K28Z033.datum808.translatedRoot
    Elkies28.K28Z033.datum806.exponent Elkies28.K28Z033.datum807.exponent Elkies28.K28Z033.datum808.exponent
    Elkies28.K28Z033.datum806.root Elkies28.K28Z033.datum807.root Elkies28.K28Z033.datum808.root
    81223 81224 81225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum806 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum806 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum806 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum807 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum807 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum807 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum808 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum808 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum808 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147220) =
      [(81223, 2), (81224, 2), (81225, 2)])

/-- Fully split scalar CSR row 147221, above 1038449. -/
theorem row_147221 : ordinaryPi (FullData.A.row (147221 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1038449) := ⟨Elkies28.K28Z033.datum811.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147221 : Fin 149155) 1038449
    Elkies28.K28Z033.datum811.translatedRoot Elkies28.K28Z033.datum812.translatedRoot Elkies28.K28Z033.datum813.translatedRoot
    Elkies28.K28Z033.datum811.exponent Elkies28.K28Z033.datum812.exponent Elkies28.K28Z033.datum813.exponent
    Elkies28.K28Z033.datum811.root Elkies28.K28Z033.datum812.root Elkies28.K28Z033.datum813.root
    81228 81229 81230
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum811 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum811 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum811 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum812 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum812 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum812 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum813 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum813 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum813 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81230, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147221) =
      [(81228, 2), (81229, 2), (81230, 2)])

/-- Fully split scalar CSR row 147222, above 1038563. -/
theorem row_147222 : ordinaryPi (FullData.A.row (147222 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1038563) := ⟨Elkies28.K28Z033.datum819.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147222 : Fin 149155) 1038563
    Elkies28.K28Z033.datum819.translatedRoot Elkies28.K28Z033.datum820.translatedRoot Elkies28.K28Z033.datum821.translatedRoot
    Elkies28.K28Z033.datum819.exponent Elkies28.K28Z033.datum820.exponent Elkies28.K28Z033.datum821.exponent
    Elkies28.K28Z033.datum819.root Elkies28.K28Z033.datum820.root Elkies28.K28Z033.datum821.root
    81236 81237 81238
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum819 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum819 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum819 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum820 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum820 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum820 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum821 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum821 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum821 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81238, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147222) =
      [(81236, 2), (81237, 2), (81238, 2)])

/-- Fully split scalar CSR row 147223, above 1038617. -/
theorem row_147223 : ordinaryPi (FullData.A.row (147223 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1038617) := ⟨Elkies28.K28Z033.datum822.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147223 : Fin 149155) 1038617
    Elkies28.K28Z033.datum822.translatedRoot Elkies28.K28Z033.datum823.translatedRoot Elkies28.K28Z033.datum824.translatedRoot
    Elkies28.K28Z033.datum822.exponent Elkies28.K28Z033.datum823.exponent Elkies28.K28Z033.datum824.exponent
    Elkies28.K28Z033.datum822.root Elkies28.K28Z033.datum823.root Elkies28.K28Z033.datum824.root
    81239 81240 81241
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum822 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum822 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum822 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum823 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum823 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum823 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum824 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum824 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum824 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81241, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147223) =
      [(81239, 2), (81240, 2), (81241, 2)])

/-- Fully split scalar CSR row 147224, above 1038623. -/
theorem row_147224 : ordinaryPi (FullData.A.row (147224 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1038623) := ⟨Elkies28.K28Z033.datum826.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147224 : Fin 149155) 1038623
    Elkies28.K28Z033.datum826.translatedRoot Elkies28.K28Z033.datum827.translatedRoot Elkies28.K28Z033.datum828.translatedRoot
    Elkies28.K28Z033.datum826.exponent Elkies28.K28Z033.datum827.exponent Elkies28.K28Z033.datum828.exponent
    Elkies28.K28Z033.datum826.root Elkies28.K28Z033.datum827.root Elkies28.K28Z033.datum828.root
    81243 81244 81245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum826 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum826 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum826 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum827 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum827 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum827 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum828 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum828 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum828 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147224) =
      [(81243, 2), (81244, 2), (81245, 2)])

/-- Fully split scalar CSR row 147225, above 1038637. -/
theorem row_147225 : ordinaryPi (FullData.A.row (147225 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1038637) := ⟨Elkies28.K28Z033.datum830.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147225 : Fin 149155) 1038637
    Elkies28.K28Z033.datum830.translatedRoot Elkies28.K28Z033.datum831.translatedRoot Elkies28.K28Z033.datum832.translatedRoot
    Elkies28.K28Z033.datum830.exponent Elkies28.K28Z033.datum831.exponent Elkies28.K28Z033.datum832.exponent
    Elkies28.K28Z033.datum830.root Elkies28.K28Z033.datum831.root Elkies28.K28Z033.datum832.root
    81247 81248 81249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum830 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum830 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum830 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum831 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum831 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum831 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum832 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum832 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum832 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147225) =
      [(81247, 2), (81248, 2), (81249, 2)])

/-- Fully split scalar CSR row 147226, above 1038727. -/
theorem row_147226 : ordinaryPi (FullData.A.row (147226 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1038727) := ⟨Elkies28.K28Z033.datum836.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147226 : Fin 149155) 1038727
    Elkies28.K28Z033.datum836.translatedRoot Elkies28.K28Z033.datum837.translatedRoot Elkies28.K28Z033.datum838.translatedRoot
    Elkies28.K28Z033.datum836.exponent Elkies28.K28Z033.datum837.exponent Elkies28.K28Z033.datum838.exponent
    Elkies28.K28Z033.datum836.root Elkies28.K28Z033.datum837.root Elkies28.K28Z033.datum838.root
    81253 81254 81255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum836 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum836 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum836 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum837 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum837 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum837 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum838 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum838 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum838 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147226) =
      [(81253, 2), (81254, 2), (81255, 2)])

/-- Fully split scalar CSR row 147227, above 1038833. -/
theorem row_147227 : ordinaryPi (FullData.A.row (147227 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1038833) := ⟨Elkies28.K28Z033.datum845.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147227 : Fin 149155) 1038833
    Elkies28.K28Z033.datum845.translatedRoot Elkies28.K28Z033.datum846.translatedRoot Elkies28.K28Z033.datum847.translatedRoot
    Elkies28.K28Z033.datum845.exponent Elkies28.K28Z033.datum846.exponent Elkies28.K28Z033.datum847.exponent
    Elkies28.K28Z033.datum845.root Elkies28.K28Z033.datum846.root Elkies28.K28Z033.datum847.root
    81262 81263 81264
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum845 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum845 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum845 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum846 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum846 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum846 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum847 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum847 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum847 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81264, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147227) =
      [(81262, 2), (81263, 2), (81264, 2)])

/-- Fully split scalar CSR row 147228, above 1038937. -/
theorem row_147228 : ordinaryPi (FullData.A.row (147228 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1038937) := ⟨Elkies28.K28Z033.datum848.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147228 : Fin 149155) 1038937
    Elkies28.K28Z033.datum848.translatedRoot Elkies28.K28Z033.datum849.translatedRoot Elkies28.K28Z033.datum850.translatedRoot
    Elkies28.K28Z033.datum848.exponent Elkies28.K28Z033.datum849.exponent Elkies28.K28Z033.datum850.exponent
    Elkies28.K28Z033.datum848.root Elkies28.K28Z033.datum849.root Elkies28.K28Z033.datum850.root
    81265 81266 81267
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum848 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum848 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum848 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum849 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum849 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum849 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum850 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum850 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum850 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81267, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147228) =
      [(81265, 2), (81266, 2), (81267, 2)])

/-- Fully split scalar CSR row 147229, above 1039067. -/
theorem row_147229 : ordinaryPi (FullData.A.row (147229 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1039067) := ⟨Elkies28.K28Z033.datum859.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147229 : Fin 149155) 1039067
    Elkies28.K28Z033.datum859.translatedRoot Elkies28.K28Z033.datum860.translatedRoot Elkies28.K28Z033.datum861.translatedRoot
    Elkies28.K28Z033.datum859.exponent Elkies28.K28Z033.datum860.exponent Elkies28.K28Z033.datum861.exponent
    Elkies28.K28Z033.datum859.root Elkies28.K28Z033.datum860.root Elkies28.K28Z033.datum861.root
    81276 81277 81278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum859 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum859 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum859 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum860 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum860 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum860 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum861 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum861 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum861 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147229) =
      [(81276, 2), (81277, 2), (81278, 2)])

/-- Fully split scalar CSR row 147230, above 1039139. -/
theorem row_147230 : ordinaryPi (FullData.A.row (147230 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1039139) := ⟨Elkies28.K28Z033.datum864.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147230 : Fin 149155) 1039139
    Elkies28.K28Z033.datum864.translatedRoot Elkies28.K28Z033.datum865.translatedRoot Elkies28.K28Z033.datum866.translatedRoot
    Elkies28.K28Z033.datum864.exponent Elkies28.K28Z033.datum865.exponent Elkies28.K28Z033.datum866.exponent
    Elkies28.K28Z033.datum864.root Elkies28.K28Z033.datum865.root Elkies28.K28Z033.datum866.root
    81281 81282 81283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum864 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum864 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum864 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum865 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum865 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum865 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum866 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum866 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum866 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147230) =
      [(81281, 2), (81282, 2), (81283, 2)])

/-- Fully split scalar CSR row 147231, above 1039481. -/
theorem row_147231 : ordinaryPi (FullData.A.row (147231 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1039481) := ⟨Elkies28.K28Z033.datum881.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147231 : Fin 149155) 1039481
    Elkies28.K28Z033.datum881.translatedRoot Elkies28.K28Z033.datum882.translatedRoot Elkies28.K28Z033.datum883.translatedRoot
    Elkies28.K28Z033.datum881.exponent Elkies28.K28Z033.datum882.exponent Elkies28.K28Z033.datum883.exponent
    Elkies28.K28Z033.datum881.root Elkies28.K28Z033.datum882.root Elkies28.K28Z033.datum883.root
    81298 81299 81300
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum881 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum881 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum881 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum882 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum882 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum882 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum883 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum883 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum883 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81300, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147231) =
      [(81298, 2), (81299, 2), (81300, 2)])

/-- Fully split scalar CSR row 147232, above 1039837. -/
theorem row_147232 : ordinaryPi (FullData.A.row (147232 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1039837) := ⟨Elkies28.K28Z033.datum892.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147232 : Fin 149155) 1039837
    Elkies28.K28Z033.datum892.translatedRoot Elkies28.K28Z033.datum893.translatedRoot Elkies28.K28Z033.datum894.translatedRoot
    Elkies28.K28Z033.datum892.exponent Elkies28.K28Z033.datum893.exponent Elkies28.K28Z033.datum894.exponent
    Elkies28.K28Z033.datum892.root Elkies28.K28Z033.datum893.root Elkies28.K28Z033.datum894.root
    81309 81310 81311
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum892 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum892 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum892 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum893 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum893 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum893 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum894 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum894 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum894 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81311, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147232) =
      [(81309, 2), (81310, 2), (81311, 2)])

/-- Fully split scalar CSR row 147233, above 1039901. -/
theorem row_147233 : ordinaryPi (FullData.A.row (147233 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1039901) := ⟨Elkies28.K28Z033.datum896.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147233 : Fin 149155) 1039901
    Elkies28.K28Z033.datum896.translatedRoot Elkies28.K28Z033.datum897.translatedRoot Elkies28.K28Z033.datum898.translatedRoot
    Elkies28.K28Z033.datum896.exponent Elkies28.K28Z033.datum897.exponent Elkies28.K28Z033.datum898.exponent
    Elkies28.K28Z033.datum896.root Elkies28.K28Z033.datum897.root Elkies28.K28Z033.datum898.root
    81313 81314 81315
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum896 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum896 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum896 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum897 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum897 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum897 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum898 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum898 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum898 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81315, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147233) =
      [(81313, 2), (81314, 2), (81315, 2)])

/-- Fully split scalar CSR row 147234, above 1040051. -/
theorem row_147234 : ordinaryPi (FullData.A.row (147234 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1040051) := ⟨Elkies28.K28Z033.datum903.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147234 : Fin 149155) 1040051
    Elkies28.K28Z033.datum903.translatedRoot Elkies28.K28Z033.datum904.translatedRoot Elkies28.K28Z033.datum905.translatedRoot
    Elkies28.K28Z033.datum903.exponent Elkies28.K28Z033.datum904.exponent Elkies28.K28Z033.datum905.exponent
    Elkies28.K28Z033.datum903.root Elkies28.K28Z033.datum904.root Elkies28.K28Z033.datum905.root
    81320 81321 81322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum903 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum903 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum903 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum904 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum904 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum904 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum905 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum905 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum905 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147234) =
      [(81320, 2), (81321, 2), (81322, 2)])

/-- Fully split scalar CSR row 147235, above 1040071. -/
theorem row_147235 : ordinaryPi (FullData.A.row (147235 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1040071) := ⟨Elkies28.K28Z033.datum908.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147235 : Fin 149155) 1040071
    Elkies28.K28Z033.datum908.translatedRoot Elkies28.K28Z033.datum909.translatedRoot Elkies28.K28Z033.datum910.translatedRoot
    Elkies28.K28Z033.datum908.exponent Elkies28.K28Z033.datum909.exponent Elkies28.K28Z033.datum910.exponent
    Elkies28.K28Z033.datum908.root Elkies28.K28Z033.datum909.root Elkies28.K28Z033.datum910.root
    81325 81326 81327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum908 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum908 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum908 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum909 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum909 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum909 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum910 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum910 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum910 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147235) =
      [(81325, 2), (81326, 2), (81327, 2)])

/-- Fully split scalar CSR row 147236, above 1040161. -/
theorem row_147236 : ordinaryPi (FullData.A.row (147236 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1040161) := ⟨Elkies28.K28Z033.datum916.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147236 : Fin 149155) 1040161
    Elkies28.K28Z033.datum916.translatedRoot Elkies28.K28Z033.datum917.translatedRoot Elkies28.K28Z033.datum918.translatedRoot
    Elkies28.K28Z033.datum916.exponent Elkies28.K28Z033.datum917.exponent Elkies28.K28Z033.datum918.exponent
    Elkies28.K28Z033.datum916.root Elkies28.K28Z033.datum917.root Elkies28.K28Z033.datum918.root
    81333 81334 81335
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum916 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum916 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum916 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum917 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum917 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum917 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum918 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum918 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum918 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81335, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147236) =
      [(81333, 2), (81334, 2), (81335, 2)])

/-- Fully split scalar CSR row 147237, above 1040183. -/
theorem row_147237 : ordinaryPi (FullData.A.row (147237 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1040183) := ⟨Elkies28.K28Z033.datum919.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147237 : Fin 149155) 1040183
    Elkies28.K28Z033.datum919.translatedRoot Elkies28.K28Z033.datum920.translatedRoot Elkies28.K28Z033.datum921.translatedRoot
    Elkies28.K28Z033.datum919.exponent Elkies28.K28Z033.datum920.exponent Elkies28.K28Z033.datum921.exponent
    Elkies28.K28Z033.datum919.root Elkies28.K28Z033.datum920.root Elkies28.K28Z033.datum921.root
    81336 81337 81338
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum919 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum919 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum919 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum920 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum920 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum920 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum921 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum921 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum921 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81338, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147237) =
      [(81336, 2), (81337, 2), (81338, 2)])

/-- Fully split scalar CSR row 147238, above 1040191. -/
theorem row_147238 : ordinaryPi (FullData.A.row (147238 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1040191) := ⟨Elkies28.K28Z033.datum923.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147238 : Fin 149155) 1040191
    Elkies28.K28Z033.datum923.translatedRoot Elkies28.K28Z033.datum924.translatedRoot Elkies28.K28Z033.datum925.translatedRoot
    Elkies28.K28Z033.datum923.exponent Elkies28.K28Z033.datum924.exponent Elkies28.K28Z033.datum925.exponent
    Elkies28.K28Z033.datum923.root Elkies28.K28Z033.datum924.root Elkies28.K28Z033.datum925.root
    81340 81341 81342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum923 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum923 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum923 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum924 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum924 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum924 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum925 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum925 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum925 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147238) =
      [(81340, 2), (81341, 2), (81342, 2)])

/-- Fully split scalar CSR row 147239, above 1040387. -/
theorem row_147239 : ordinaryPi (FullData.A.row (147239 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1040387) := ⟨Elkies28.K28Z033.datum931.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147239 : Fin 149155) 1040387
    Elkies28.K28Z033.datum931.translatedRoot Elkies28.K28Z033.datum932.translatedRoot Elkies28.K28Z033.datum933.translatedRoot
    Elkies28.K28Z033.datum931.exponent Elkies28.K28Z033.datum932.exponent Elkies28.K28Z033.datum933.exponent
    Elkies28.K28Z033.datum931.root Elkies28.K28Z033.datum932.root Elkies28.K28Z033.datum933.root
    81348 81349 81350
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum931 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum931 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum931 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum932 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum932 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum932 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum933 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum933 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum933 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81350, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147239) =
      [(81348, 2), (81349, 2), (81350, 2)])

/-- Fully split scalar CSR row 147240, above 1040411. -/
theorem row_147240 : ordinaryPi (FullData.A.row (147240 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1040411) := ⟨Elkies28.K28Z033.datum935.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147240 : Fin 149155) 1040411
    Elkies28.K28Z033.datum935.translatedRoot Elkies28.K28Z033.datum936.translatedRoot Elkies28.K28Z033.datum937.translatedRoot
    Elkies28.K28Z033.datum935.exponent Elkies28.K28Z033.datum936.exponent Elkies28.K28Z033.datum937.exponent
    Elkies28.K28Z033.datum935.root Elkies28.K28Z033.datum936.root Elkies28.K28Z033.datum937.root
    81352 81353 81354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum935 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum935 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum935 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum936 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum936 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum936 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum937 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum937 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum937 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147240) =
      [(81352, 2), (81353, 2), (81354, 2)])

/-- Fully split scalar CSR row 147241, above 1040489. -/
theorem row_147241 : ordinaryPi (FullData.A.row (147241 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1040489) := ⟨Elkies28.K28Z033.datum941.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147241 : Fin 149155) 1040489
    Elkies28.K28Z033.datum941.translatedRoot Elkies28.K28Z033.datum942.translatedRoot Elkies28.K28Z033.datum943.translatedRoot
    Elkies28.K28Z033.datum941.exponent Elkies28.K28Z033.datum942.exponent Elkies28.K28Z033.datum943.exponent
    Elkies28.K28Z033.datum941.root Elkies28.K28Z033.datum942.root Elkies28.K28Z033.datum943.root
    81358 81359 81360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum941 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum941 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum941 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum942 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum942 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum942 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum943 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum943 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum943 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147241) =
      [(81358, 2), (81359, 2), (81360, 2)])

/-- Fully split scalar CSR row 147242, above 1040717. -/
theorem row_147242 : ordinaryPi (FullData.A.row (147242 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1040717) := ⟨Elkies28.K28Z033.datum952.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147242 : Fin 149155) 1040717
    Elkies28.K28Z033.datum952.translatedRoot Elkies28.K28Z033.datum953.translatedRoot Elkies28.K28Z033.datum954.translatedRoot
    Elkies28.K28Z033.datum952.exponent Elkies28.K28Z033.datum953.exponent Elkies28.K28Z033.datum954.exponent
    Elkies28.K28Z033.datum952.root Elkies28.K28Z033.datum953.root Elkies28.K28Z033.datum954.root
    81369 81370 81371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum952 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum952 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum952 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum953 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum953 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum953 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum954 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum954 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum954 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147242) =
      [(81369, 2), (81370, 2), (81371, 2)])

/-- Fully split scalar CSR row 147243, above 1040779. -/
theorem row_147243 : ordinaryPi (FullData.A.row (147243 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1040779) := ⟨Elkies28.K28Z033.datum958.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147243 : Fin 149155) 1040779
    Elkies28.K28Z033.datum958.translatedRoot Elkies28.K28Z033.datum959.translatedRoot Elkies28.K28Z033.datum960.translatedRoot
    Elkies28.K28Z033.datum958.exponent Elkies28.K28Z033.datum959.exponent Elkies28.K28Z033.datum960.exponent
    Elkies28.K28Z033.datum958.root Elkies28.K28Z033.datum959.root Elkies28.K28Z033.datum960.root
    81375 81376 81377
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum958 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum958 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum958 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum959 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum959 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum959 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum960 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum960 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum960 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81377, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147243) =
      [(81375, 2), (81376, 2), (81377, 2)])

/-- Fully split scalar CSR row 147244, above 1040833. -/
theorem row_147244 : ordinaryPi (FullData.A.row (147244 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1040833) := ⟨Elkies28.K28Z033.datum966.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147244 : Fin 149155) 1040833
    Elkies28.K28Z033.datum966.translatedRoot Elkies28.K28Z033.datum967.translatedRoot Elkies28.K28Z033.datum968.translatedRoot
    Elkies28.K28Z033.datum966.exponent Elkies28.K28Z033.datum967.exponent Elkies28.K28Z033.datum968.exponent
    Elkies28.K28Z033.datum966.root Elkies28.K28Z033.datum967.root Elkies28.K28Z033.datum968.root
    81383 81384 81385
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum966 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum966 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum966 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum967 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum967 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum967 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum968 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum968 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum968 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81385, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147244) =
      [(81383, 2), (81384, 2), (81385, 2)])

/-- Fully split scalar CSR row 147245, above 1040989. -/
theorem row_147245 : ordinaryPi (FullData.A.row (147245 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1040989) := ⟨Elkies28.K28Z033.datum975.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147245 : Fin 149155) 1040989
    Elkies28.K28Z033.datum975.translatedRoot Elkies28.K28Z033.datum976.translatedRoot Elkies28.K28Z033.datum977.translatedRoot
    Elkies28.K28Z033.datum975.exponent Elkies28.K28Z033.datum976.exponent Elkies28.K28Z033.datum977.exponent
    Elkies28.K28Z033.datum975.root Elkies28.K28Z033.datum976.root Elkies28.K28Z033.datum977.root
    81392 81393 81394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum975 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum975 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum975 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum976 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum976 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum976 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum977 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum977 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum977 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147245) =
      [(81392, 2), (81393, 2), (81394, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
