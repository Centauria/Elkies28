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
/-- Fully split scalar CSR row 138546, above 342347. -/
theorem row_138546 : ordinaryPi (FullData.A.row (138546 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342347) := ⟨Elkies28.K28Q029.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138546 : Fin 149155) 342347
    Elkies28.K28Q029.datum332.translatedRoot Elkies28.K28Q029.datum333.translatedRoot Elkies28.K28Q029.datum334.translatedRoot
    Elkies28.K28Q029.datum332.exponent Elkies28.K28Q029.datum333.exponent Elkies28.K28Q029.datum334.exponent
    Elkies28.K28Q029.datum332.root Elkies28.K28Q029.datum333.root Elkies28.K28Q029.datum334.root
    29349 29350 29351
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum332 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum332 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum332 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum333 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum333 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum334 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum334 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29351, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138546) =
      [(29349, 2), (29350, 2), (29351, 2)])

/-- Fully split scalar CSR row 138547, above 342373. -/
theorem row_138547 : ordinaryPi (FullData.A.row (138547 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342373) := ⟨Elkies28.K28Q029.datum337.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138547 : Fin 149155) 342373
    Elkies28.K28Q029.datum337.translatedRoot Elkies28.K28Q029.datum338.translatedRoot Elkies28.K28Q029.datum339.translatedRoot
    Elkies28.K28Q029.datum337.exponent Elkies28.K28Q029.datum338.exponent Elkies28.K28Q029.datum339.exponent
    Elkies28.K28Q029.datum337.root Elkies28.K28Q029.datum338.root Elkies28.K28Q029.datum339.root
    29354 29355 29356
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum337 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum337 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum338 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum338 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum338 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum339 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum339 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum339 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29356, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138547) =
      [(29354, 2), (29355, 2), (29356, 2)])

/-- Fully split scalar CSR row 138548, above 342413. -/
theorem row_138548 : ordinaryPi (FullData.A.row (138548 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342413) := ⟨Elkies28.K28Q029.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138548 : Fin 149155) 342413
    Elkies28.K28Q029.datum342.translatedRoot Elkies28.K28Q029.datum343.translatedRoot Elkies28.K28Q029.datum344.translatedRoot
    Elkies28.K28Q029.datum342.exponent Elkies28.K28Q029.datum343.exponent Elkies28.K28Q029.datum344.exponent
    Elkies28.K28Q029.datum342.root Elkies28.K28Q029.datum343.root Elkies28.K28Q029.datum344.root
    29359 29360 29361
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum342 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum342 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum342 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum343 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum343 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum344 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum344 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29361, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138548) =
      [(29359, 2), (29360, 2), (29361, 2)])

/-- Fully split scalar CSR row 138549, above 342469. -/
theorem row_138549 : ordinaryPi (FullData.A.row (138549 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342469) := ⟨Elkies28.K28Q029.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138549 : Fin 149155) 342469
    Elkies28.K28Q029.datum347.translatedRoot Elkies28.K28Q029.datum348.translatedRoot Elkies28.K28Q029.datum349.translatedRoot
    Elkies28.K28Q029.datum347.exponent Elkies28.K28Q029.datum348.exponent Elkies28.K28Q029.datum349.exponent
    Elkies28.K28Q029.datum347.root Elkies28.K28Q029.datum348.root Elkies28.K28Q029.datum349.root
    29364 29365 29366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum347 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum347 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum348 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum348 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum349 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum349 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138549) =
      [(29364, 2), (29365, 2), (29366, 2)])

/-- Fully split scalar CSR row 138550, above 342497. -/
theorem row_138550 : ordinaryPi (FullData.A.row (138550 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342497) := ⟨Elkies28.K28Q029.datum351.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138550 : Fin 149155) 342497
    Elkies28.K28Q029.datum351.translatedRoot Elkies28.K28Q029.datum352.translatedRoot Elkies28.K28Q029.datum353.translatedRoot
    Elkies28.K28Q029.datum351.exponent Elkies28.K28Q029.datum352.exponent Elkies28.K28Q029.datum353.exponent
    Elkies28.K28Q029.datum351.root Elkies28.K28Q029.datum352.root Elkies28.K28Q029.datum353.root
    29368 29369 29370
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum351 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum351 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum351 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum352 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum352 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum353 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum353 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum353 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29370, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138550) =
      [(29368, 2), (29369, 2), (29370, 2)])

/-- Fully split scalar CSR row 138551, above 342653. -/
theorem row_138551 : ordinaryPi (FullData.A.row (138551 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342653) := ⟨Elkies28.K28Q029.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138551 : Fin 149155) 342653
    Elkies28.K28Q029.datum360.translatedRoot Elkies28.K28Q029.datum361.translatedRoot Elkies28.K28Q029.datum362.translatedRoot
    Elkies28.K28Q029.datum360.exponent Elkies28.K28Q029.datum361.exponent Elkies28.K28Q029.datum362.exponent
    Elkies28.K28Q029.datum360.root Elkies28.K28Q029.datum361.root Elkies28.K28Q029.datum362.root
    29377 29378 29379
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum360 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum360 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum361 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum361 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum362 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum362 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum362 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29379, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138551) =
      [(29377, 2), (29378, 2), (29379, 2)])

/-- Fully split scalar CSR row 138552, above 342733. -/
theorem row_138552 : ordinaryPi (FullData.A.row (138552 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342733) := ⟨Elkies28.K28Q029.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138552 : Fin 149155) 342733
    Elkies28.K28Q029.datum368.translatedRoot Elkies28.K28Q029.datum369.translatedRoot Elkies28.K28Q029.datum370.translatedRoot
    Elkies28.K28Q029.datum368.exponent Elkies28.K28Q029.datum369.exponent Elkies28.K28Q029.datum370.exponent
    Elkies28.K28Q029.datum368.root Elkies28.K28Q029.datum369.root Elkies28.K28Q029.datum370.root
    29385 29386 29387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum368 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum368 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum368 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum369 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum369 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum369 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum370 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum370 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum370 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138552) =
      [(29385, 2), (29386, 2), (29387, 2)])

/-- Fully split scalar CSR row 138553, above 342899. -/
theorem row_138553 : ordinaryPi (FullData.A.row (138553 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342899) := ⟨Elkies28.K28Q029.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138553 : Fin 149155) 342899
    Elkies28.K28Q029.datum375.translatedRoot Elkies28.K28Q029.datum376.translatedRoot Elkies28.K28Q029.datum377.translatedRoot
    Elkies28.K28Q029.datum375.exponent Elkies28.K28Q029.datum376.exponent Elkies28.K28Q029.datum377.exponent
    Elkies28.K28Q029.datum375.root Elkies28.K28Q029.datum376.root Elkies28.K28Q029.datum377.root
    29392 29393 29394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum375 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum375 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum375 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum376 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum376 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum377 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum377 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum377 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138553) =
      [(29392, 2), (29393, 2), (29394, 2)])

/-- Fully split scalar CSR row 138554, above 343153. -/
theorem row_138554 : ordinaryPi (FullData.A.row (138554 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 343153) := ⟨Elkies28.K28Q029.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138554 : Fin 149155) 343153
    Elkies28.K28Q029.datum388.translatedRoot Elkies28.K28Q029.datum389.translatedRoot Elkies28.K28Q029.datum390.translatedRoot
    Elkies28.K28Q029.datum388.exponent Elkies28.K28Q029.datum389.exponent Elkies28.K28Q029.datum390.exponent
    Elkies28.K28Q029.datum388.root Elkies28.K28Q029.datum389.root Elkies28.K28Q029.datum390.root
    29405 29406 29407
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum388 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum388 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum388 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum389 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum389 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum390 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum390 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29407, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138554) =
      [(29405, 2), (29406, 2), (29407, 2)])

/-- Fully split scalar CSR row 138555, above 343199. -/
theorem row_138555 : ordinaryPi (FullData.A.row (138555 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 343199) := ⟨Elkies28.K28Q029.datum392.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138555 : Fin 149155) 343199
    Elkies28.K28Q029.datum392.translatedRoot Elkies28.K28Q029.datum393.translatedRoot Elkies28.K28Q029.datum394.translatedRoot
    Elkies28.K28Q029.datum392.exponent Elkies28.K28Q029.datum393.exponent Elkies28.K28Q029.datum394.exponent
    Elkies28.K28Q029.datum392.root Elkies28.K28Q029.datum393.root Elkies28.K28Q029.datum394.root
    29409 29410 29411
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum392 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum392 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum392 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum393 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum393 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum393 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum394 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum394 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum394 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29411, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138555) =
      [(29409, 2), (29410, 2), (29411, 2)])

/-- Fully split scalar CSR row 138556, above 343243. -/
theorem row_138556 : ordinaryPi (FullData.A.row (138556 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 343243) := ⟨Elkies28.K28Q029.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138556 : Fin 149155) 343243
    Elkies28.K28Q029.datum396.translatedRoot Elkies28.K28Q029.datum397.translatedRoot Elkies28.K28Q029.datum398.translatedRoot
    Elkies28.K28Q029.datum396.exponent Elkies28.K28Q029.datum397.exponent Elkies28.K28Q029.datum398.exponent
    Elkies28.K28Q029.datum396.root Elkies28.K28Q029.datum397.root Elkies28.K28Q029.datum398.root
    29413 29414 29415
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum396 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum396 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum396 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum397 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum397 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum397 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum398 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum398 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum398 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29415, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138556) =
      [(29413, 2), (29414, 2), (29415, 2)])

/-- Fully split scalar CSR row 138557, above 343289. -/
theorem row_138557 : ordinaryPi (FullData.A.row (138557 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 343289) := ⟨Elkies28.K28Q030.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138557 : Fin 149155) 343289
    Elkies28.K28Q030.datum001.translatedRoot Elkies28.K28Q030.datum002.translatedRoot Elkies28.K28Q030.datum003.translatedRoot
    Elkies28.K28Q030.datum001.exponent Elkies28.K28Q030.datum002.exponent Elkies28.K28Q030.datum003.exponent
    Elkies28.K28Q030.datum001.root Elkies28.K28Q030.datum002.root Elkies28.K28Q030.datum003.root
    29418 29419 29420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum001 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum001 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum001 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum002 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum002 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum002 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum003 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum003 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum003 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138557) =
      [(29418, 2), (29419, 2), (29420, 2)])

/-- Fully split scalar CSR row 138558, above 343307. -/
theorem row_138558 : ordinaryPi (FullData.A.row (138558 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 343307) := ⟨Elkies28.K28Q030.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138558 : Fin 149155) 343307
    Elkies28.K28Q030.datum005.translatedRoot Elkies28.K28Q030.datum006.translatedRoot Elkies28.K28Q030.datum007.translatedRoot
    Elkies28.K28Q030.datum005.exponent Elkies28.K28Q030.datum006.exponent Elkies28.K28Q030.datum007.exponent
    Elkies28.K28Q030.datum005.root Elkies28.K28Q030.datum006.root Elkies28.K28Q030.datum007.root
    29422 29423 29424
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum005 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum005 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum005 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum006 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum006 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum006 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum007 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum007 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29424, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138558) =
      [(29422, 2), (29423, 2), (29424, 2)])

/-- Fully split scalar CSR row 138559, above 343373. -/
theorem row_138559 : ordinaryPi (FullData.A.row (138559 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 343373) := ⟨Elkies28.K28Q030.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138559 : Fin 149155) 343373
    Elkies28.K28Q030.datum012.translatedRoot Elkies28.K28Q030.datum013.translatedRoot Elkies28.K28Q030.datum014.translatedRoot
    Elkies28.K28Q030.datum012.exponent Elkies28.K28Q030.datum013.exponent Elkies28.K28Q030.datum014.exponent
    Elkies28.K28Q030.datum012.root Elkies28.K28Q030.datum013.root Elkies28.K28Q030.datum014.root
    29429 29430 29431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum012 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum012 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum013 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum013 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum014 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum014 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138559) =
      [(29429, 2), (29430, 2), (29431, 2)])

/-- Fully split scalar CSR row 138560, above 343393. -/
theorem row_138560 : ordinaryPi (FullData.A.row (138560 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 343393) := ⟨Elkies28.K28Q030.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138560 : Fin 149155) 343393
    Elkies28.K28Q030.datum018.translatedRoot Elkies28.K28Q030.datum019.translatedRoot Elkies28.K28Q030.datum020.translatedRoot
    Elkies28.K28Q030.datum018.exponent Elkies28.K28Q030.datum019.exponent Elkies28.K28Q030.datum020.exponent
    Elkies28.K28Q030.datum018.root Elkies28.K28Q030.datum019.root Elkies28.K28Q030.datum020.root
    29435 29436 29437
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum018 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum018 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum018 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum019 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum019 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum019 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum020 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum020 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29437, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138560) =
      [(29435, 2), (29436, 2), (29437, 2)])

/-- Fully split scalar CSR row 138561, above 343481. -/
theorem row_138561 : ordinaryPi (FullData.A.row (138561 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 343481) := ⟨Elkies28.K28Q030.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138561 : Fin 149155) 343481
    Elkies28.K28Q030.datum024.translatedRoot Elkies28.K28Q030.datum025.translatedRoot Elkies28.K28Q030.datum026.translatedRoot
    Elkies28.K28Q030.datum024.exponent Elkies28.K28Q030.datum025.exponent Elkies28.K28Q030.datum026.exponent
    Elkies28.K28Q030.datum024.root Elkies28.K28Q030.datum025.root Elkies28.K28Q030.datum026.root
    29441 29442 29443
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum024 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum024 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum025 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum025 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum026 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum026 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum026 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29443, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138561) =
      [(29441, 2), (29442, 2), (29443, 2)])

/-- Fully split scalar CSR row 138562, above 343547. -/
theorem row_138562 : ordinaryPi (FullData.A.row (138562 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 343547) := ⟨Elkies28.K28Q030.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138562 : Fin 149155) 343547
    Elkies28.K28Q030.datum029.translatedRoot Elkies28.K28Q030.datum030.translatedRoot Elkies28.K28Q030.datum031.translatedRoot
    Elkies28.K28Q030.datum029.exponent Elkies28.K28Q030.datum030.exponent Elkies28.K28Q030.datum031.exponent
    Elkies28.K28Q030.datum029.root Elkies28.K28Q030.datum030.root Elkies28.K28Q030.datum031.root
    29446 29447 29448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum029 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum029 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum029 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum030 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum030 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum030 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum031 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum031 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum031 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138562) =
      [(29446, 2), (29447, 2), (29448, 2)])

/-- Fully split scalar CSR row 138563, above 343601. -/
theorem row_138563 : ordinaryPi (FullData.A.row (138563 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 343601) := ⟨Elkies28.K28Q030.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138563 : Fin 149155) 343601
    Elkies28.K28Q030.datum035.translatedRoot Elkies28.K28Q030.datum036.translatedRoot Elkies28.K28Q030.datum037.translatedRoot
    Elkies28.K28Q030.datum035.exponent Elkies28.K28Q030.datum036.exponent Elkies28.K28Q030.datum037.exponent
    Elkies28.K28Q030.datum035.root Elkies28.K28Q030.datum036.root Elkies28.K28Q030.datum037.root
    29452 29453 29454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum035 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum035 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum035 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum036 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum036 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum036 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum037 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum037 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum037 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138563) =
      [(29452, 2), (29453, 2), (29454, 2)])

/-- Fully split scalar CSR row 138564, above 343687. -/
theorem row_138564 : ordinaryPi (FullData.A.row (138564 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 343687) := ⟨Elkies28.K28Q030.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138564 : Fin 149155) 343687
    Elkies28.K28Q030.datum042.translatedRoot Elkies28.K28Q030.datum043.translatedRoot Elkies28.K28Q030.datum044.translatedRoot
    Elkies28.K28Q030.datum042.exponent Elkies28.K28Q030.datum043.exponent Elkies28.K28Q030.datum044.exponent
    Elkies28.K28Q030.datum042.root Elkies28.K28Q030.datum043.root Elkies28.K28Q030.datum044.root
    29459 29460 29461
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum042 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum042 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum042 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum043 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum043 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum043 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum044 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum044 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum044 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29461, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138564) =
      [(29459, 2), (29460, 2), (29461, 2)])

/-- Fully split scalar CSR row 138565, above 343901. -/
theorem row_138565 : ordinaryPi (FullData.A.row (138565 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 343901) := ⟨Elkies28.K28Q030.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138565 : Fin 149155) 343901
    Elkies28.K28Q030.datum054.translatedRoot Elkies28.K28Q030.datum055.translatedRoot Elkies28.K28Q030.datum056.translatedRoot
    Elkies28.K28Q030.datum054.exponent Elkies28.K28Q030.datum055.exponent Elkies28.K28Q030.datum056.exponent
    Elkies28.K28Q030.datum054.root Elkies28.K28Q030.datum055.root Elkies28.K28Q030.datum056.root
    29471 29472 29473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum054 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum054 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum055 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum055 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum056 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum056 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138565) =
      [(29471, 2), (29472, 2), (29473, 2)])

/-- Fully split scalar CSR row 138566, above 343913. -/
theorem row_138566 : ordinaryPi (FullData.A.row (138566 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 343913) := ⟨Elkies28.K28Q030.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138566 : Fin 149155) 343913
    Elkies28.K28Q030.datum057.translatedRoot Elkies28.K28Q030.datum058.translatedRoot Elkies28.K28Q030.datum059.translatedRoot
    Elkies28.K28Q030.datum057.exponent Elkies28.K28Q030.datum058.exponent Elkies28.K28Q030.datum059.exponent
    Elkies28.K28Q030.datum057.root Elkies28.K28Q030.datum058.root Elkies28.K28Q030.datum059.root
    29474 29475 29476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum057 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum057 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum058 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum058 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum059 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum059 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138566) =
      [(29474, 2), (29475, 2), (29476, 2)])

/-- Fully split scalar CSR row 138567, above 343963. -/
theorem row_138567 : ordinaryPi (FullData.A.row (138567 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 343963) := ⟨Elkies28.K28Q030.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138567 : Fin 149155) 343963
    Elkies28.K28Q030.datum061.translatedRoot Elkies28.K28Q030.datum062.translatedRoot Elkies28.K28Q030.datum063.translatedRoot
    Elkies28.K28Q030.datum061.exponent Elkies28.K28Q030.datum062.exponent Elkies28.K28Q030.datum063.exponent
    Elkies28.K28Q030.datum061.root Elkies28.K28Q030.datum062.root Elkies28.K28Q030.datum063.root
    29478 29479 29480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum061 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum061 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum061 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum062 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum062 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum062 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum063 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum063 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138567) =
      [(29478, 2), (29479, 2), (29480, 2)])

/-- Fully split scalar CSR row 138568, above 343997. -/
theorem row_138568 : ordinaryPi (FullData.A.row (138568 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 343997) := ⟨Elkies28.K28Q030.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138568 : Fin 149155) 343997
    Elkies28.K28Q030.datum064.translatedRoot Elkies28.K28Q030.datum065.translatedRoot Elkies28.K28Q030.datum066.translatedRoot
    Elkies28.K28Q030.datum064.exponent Elkies28.K28Q030.datum065.exponent Elkies28.K28Q030.datum066.exponent
    Elkies28.K28Q030.datum064.root Elkies28.K28Q030.datum065.root Elkies28.K28Q030.datum066.root
    29481 29482 29483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum064 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum064 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum065 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum065 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum066 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum066 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138568) =
      [(29481, 2), (29482, 2), (29483, 2)])

/-- Fully split scalar CSR row 138569, above 344039. -/
theorem row_138569 : ordinaryPi (FullData.A.row (138569 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 344039) := ⟨Elkies28.K28Q030.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138569 : Fin 149155) 344039
    Elkies28.K28Q030.datum069.translatedRoot Elkies28.K28Q030.datum070.translatedRoot Elkies28.K28Q030.datum071.translatedRoot
    Elkies28.K28Q030.datum069.exponent Elkies28.K28Q030.datum070.exponent Elkies28.K28Q030.datum071.exponent
    Elkies28.K28Q030.datum069.root Elkies28.K28Q030.datum070.root Elkies28.K28Q030.datum071.root
    29486 29487 29488
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum069 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum069 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum070 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum070 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum071 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum071 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum071 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29488, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138569) =
      [(29486, 2), (29487, 2), (29488, 2)])

/-- Fully split scalar CSR row 138570, above 344167. -/
theorem row_138570 : ordinaryPi (FullData.A.row (138570 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 344167) := ⟨Elkies28.K28Q030.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138570 : Fin 149155) 344167
    Elkies28.K28Q030.datum076.translatedRoot Elkies28.K28Q030.datum077.translatedRoot Elkies28.K28Q030.datum078.translatedRoot
    Elkies28.K28Q030.datum076.exponent Elkies28.K28Q030.datum077.exponent Elkies28.K28Q030.datum078.exponent
    Elkies28.K28Q030.datum076.root Elkies28.K28Q030.datum077.root Elkies28.K28Q030.datum078.root
    29493 29494 29495
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum076 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum076 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum077 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum077 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum078 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum078 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29495, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138570) =
      [(29493, 2), (29494, 2), (29495, 2)])

/-- Fully split scalar CSR row 138571, above 344177. -/
theorem row_138571 : ordinaryPi (FullData.A.row (138571 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 344177) := ⟨Elkies28.K28Q030.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138571 : Fin 149155) 344177
    Elkies28.K28Q030.datum081.translatedRoot Elkies28.K28Q030.datum082.translatedRoot Elkies28.K28Q030.datum083.translatedRoot
    Elkies28.K28Q030.datum081.exponent Elkies28.K28Q030.datum082.exponent Elkies28.K28Q030.datum083.exponent
    Elkies28.K28Q030.datum081.root Elkies28.K28Q030.datum082.root Elkies28.K28Q030.datum083.root
    29498 29499 29500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum081 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum081 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum081 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum082 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum082 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum082 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum083 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum083 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum083 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138571) =
      [(29498, 2), (29499, 2), (29500, 2)])

/-- Fully split scalar CSR row 138572, above 344243. -/
theorem row_138572 : ordinaryPi (FullData.A.row (138572 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 344243) := ⟨Elkies28.K28Q030.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138572 : Fin 149155) 344243
    Elkies28.K28Q030.datum088.translatedRoot Elkies28.K28Q030.datum089.translatedRoot Elkies28.K28Q030.datum090.translatedRoot
    Elkies28.K28Q030.datum088.exponent Elkies28.K28Q030.datum089.exponent Elkies28.K28Q030.datum090.exponent
    Elkies28.K28Q030.datum088.root Elkies28.K28Q030.datum089.root Elkies28.K28Q030.datum090.root
    29505 29506 29507
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum088 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum088 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum088 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum089 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum089 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum090 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum090 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29507, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138572) =
      [(29505, 2), (29506, 2), (29507, 2)])

/-- Fully split scalar CSR row 138573, above 344263. -/
theorem row_138573 : ordinaryPi (FullData.A.row (138573 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 344263) := ⟨Elkies28.K28Q030.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138573 : Fin 149155) 344263
    Elkies28.K28Q030.datum093.translatedRoot Elkies28.K28Q030.datum094.translatedRoot Elkies28.K28Q030.datum095.translatedRoot
    Elkies28.K28Q030.datum093.exponent Elkies28.K28Q030.datum094.exponent Elkies28.K28Q030.datum095.exponent
    Elkies28.K28Q030.datum093.root Elkies28.K28Q030.datum094.root Elkies28.K28Q030.datum095.root
    29510 29511 29512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum093 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum093 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum093 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum094 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum094 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum094 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum095 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum095 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138573) =
      [(29510, 2), (29511, 2), (29512, 2)])

/-- Fully split scalar CSR row 138574, above 344293. -/
theorem row_138574 : ordinaryPi (FullData.A.row (138574 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 344293) := ⟨Elkies28.K28Q030.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138574 : Fin 149155) 344293
    Elkies28.K28Q030.datum096.translatedRoot Elkies28.K28Q030.datum097.translatedRoot Elkies28.K28Q030.datum098.translatedRoot
    Elkies28.K28Q030.datum096.exponent Elkies28.K28Q030.datum097.exponent Elkies28.K28Q030.datum098.exponent
    Elkies28.K28Q030.datum096.root Elkies28.K28Q030.datum097.root Elkies28.K28Q030.datum098.root
    29513 29514 29515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum096 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum096 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum097 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum097 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum098 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum098 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum098 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138574) =
      [(29513, 2), (29514, 2), (29515, 2)])

/-- Fully split scalar CSR row 138575, above 344327. -/
theorem row_138575 : ordinaryPi (FullData.A.row (138575 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 344327) := ⟨Elkies28.K28Q030.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138575 : Fin 149155) 344327
    Elkies28.K28Q030.datum099.translatedRoot Elkies28.K28Q030.datum100.translatedRoot Elkies28.K28Q030.datum101.translatedRoot
    Elkies28.K28Q030.datum099.exponent Elkies28.K28Q030.datum100.exponent Elkies28.K28Q030.datum101.exponent
    Elkies28.K28Q030.datum099.root Elkies28.K28Q030.datum100.root Elkies28.K28Q030.datum101.root
    29516 29517 29518
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum099 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum099 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum099 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum100 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum100 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum100 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum101 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum101 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29518, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138575) =
      [(29516, 2), (29517, 2), (29518, 2)])

/-- Fully split scalar CSR row 138576, above 344497. -/
theorem row_138576 : ordinaryPi (FullData.A.row (138576 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 344497) := ⟨Elkies28.K28Q030.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138576 : Fin 149155) 344497
    Elkies28.K28Q030.datum108.translatedRoot Elkies28.K28Q030.datum109.translatedRoot Elkies28.K28Q030.datum110.translatedRoot
    Elkies28.K28Q030.datum108.exponent Elkies28.K28Q030.datum109.exponent Elkies28.K28Q030.datum110.exponent
    Elkies28.K28Q030.datum108.root Elkies28.K28Q030.datum109.root Elkies28.K28Q030.datum110.root
    29525 29526 29527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum108 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum108 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum108 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum109 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum109 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum109 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum110 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum110 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum110 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138576) =
      [(29525, 2), (29526, 2), (29527, 2)])

/-- Fully split scalar CSR row 138577, above 344693. -/
theorem row_138577 : ordinaryPi (FullData.A.row (138577 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 344693) := ⟨Elkies28.K28Q030.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138577 : Fin 149155) 344693
    Elkies28.K28Q030.datum120.translatedRoot Elkies28.K28Q030.datum121.translatedRoot Elkies28.K28Q030.datum122.translatedRoot
    Elkies28.K28Q030.datum120.exponent Elkies28.K28Q030.datum121.exponent Elkies28.K28Q030.datum122.exponent
    Elkies28.K28Q030.datum120.root Elkies28.K28Q030.datum121.root Elkies28.K28Q030.datum122.root
    29537 29538 29539
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum120 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum120 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum121 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum121 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum122 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum122 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum122 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29539, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138577) =
      [(29537, 2), (29538, 2), (29539, 2)])

/-- Fully split scalar CSR row 138578, above 344843. -/
theorem row_138578 : ordinaryPi (FullData.A.row (138578 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 344843) := ⟨Elkies28.K28Q030.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138578 : Fin 149155) 344843
    Elkies28.K28Q030.datum131.translatedRoot Elkies28.K28Q030.datum132.translatedRoot Elkies28.K28Q030.datum133.translatedRoot
    Elkies28.K28Q030.datum131.exponent Elkies28.K28Q030.datum132.exponent Elkies28.K28Q030.datum133.exponent
    Elkies28.K28Q030.datum131.root Elkies28.K28Q030.datum132.root Elkies28.K28Q030.datum133.root
    29548 29549 29550
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum131 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum131 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum131 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum132 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum132 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum132 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum133 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum133 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum133 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29550, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138578) =
      [(29548, 2), (29549, 2), (29550, 2)])

/-- Fully split scalar CSR row 138579, above 344941. -/
theorem row_138579 : ordinaryPi (FullData.A.row (138579 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 344941) := ⟨Elkies28.K28Q030.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138579 : Fin 149155) 344941
    Elkies28.K28Q030.datum140.translatedRoot Elkies28.K28Q030.datum141.translatedRoot Elkies28.K28Q030.datum142.translatedRoot
    Elkies28.K28Q030.datum140.exponent Elkies28.K28Q030.datum141.exponent Elkies28.K28Q030.datum142.exponent
    Elkies28.K28Q030.datum140.root Elkies28.K28Q030.datum141.root Elkies28.K28Q030.datum142.root
    29557 29558 29559
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum140 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum140 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum141 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum141 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum141 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum142 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum142 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29559, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138579) =
      [(29557, 2), (29558, 2), (29559, 2)])

/-- Fully split scalar CSR row 138580, above 345017. -/
theorem row_138580 : ordinaryPi (FullData.A.row (138580 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 345017) := ⟨Elkies28.K28Q030.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138580 : Fin 149155) 345017
    Elkies28.K28Q030.datum147.translatedRoot Elkies28.K28Q030.datum148.translatedRoot Elkies28.K28Q030.datum149.translatedRoot
    Elkies28.K28Q030.datum147.exponent Elkies28.K28Q030.datum148.exponent Elkies28.K28Q030.datum149.exponent
    Elkies28.K28Q030.datum147.root Elkies28.K28Q030.datum148.root Elkies28.K28Q030.datum149.root
    29564 29565 29566
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum147 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum147 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum147 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum148 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum148 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum148 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum149 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum149 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum149 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29566, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138580) =
      [(29564, 2), (29565, 2), (29566, 2)])

/-- Fully split scalar CSR row 138581, above 345181. -/
theorem row_138581 : ordinaryPi (FullData.A.row (138581 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 345181) := ⟨Elkies28.K28Q030.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138581 : Fin 149155) 345181
    Elkies28.K28Q030.datum156.translatedRoot Elkies28.K28Q030.datum157.translatedRoot Elkies28.K28Q030.datum158.translatedRoot
    Elkies28.K28Q030.datum156.exponent Elkies28.K28Q030.datum157.exponent Elkies28.K28Q030.datum158.exponent
    Elkies28.K28Q030.datum156.root Elkies28.K28Q030.datum157.root Elkies28.K28Q030.datum158.root
    29573 29574 29575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum156 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum156 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum156 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum157 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum157 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum157 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum158 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum158 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum158 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138581) =
      [(29573, 2), (29574, 2), (29575, 2)])

/-- Fully split scalar CSR row 138582, above 345379. -/
theorem row_138582 : ordinaryPi (FullData.A.row (138582 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 345379) := ⟨Elkies28.K28Q030.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138582 : Fin 149155) 345379
    Elkies28.K28Q030.datum165.translatedRoot Elkies28.K28Q030.datum166.translatedRoot Elkies28.K28Q030.datum167.translatedRoot
    Elkies28.K28Q030.datum165.exponent Elkies28.K28Q030.datum166.exponent Elkies28.K28Q030.datum167.exponent
    Elkies28.K28Q030.datum165.root Elkies28.K28Q030.datum166.root Elkies28.K28Q030.datum167.root
    29582 29583 29584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum165 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum165 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum166 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum166 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum166 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum167 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum167 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum167 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138582) =
      [(29582, 2), (29583, 2), (29584, 2)])

/-- Fully split scalar CSR row 138583, above 345461. -/
theorem row_138583 : ordinaryPi (FullData.A.row (138583 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 345461) := ⟨Elkies28.K28Q030.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138583 : Fin 149155) 345461
    Elkies28.K28Q030.datum169.translatedRoot Elkies28.K28Q030.datum170.translatedRoot Elkies28.K28Q030.datum171.translatedRoot
    Elkies28.K28Q030.datum169.exponent Elkies28.K28Q030.datum170.exponent Elkies28.K28Q030.datum171.exponent
    Elkies28.K28Q030.datum169.root Elkies28.K28Q030.datum170.root Elkies28.K28Q030.datum171.root
    29586 29587 29588
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum169 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum169 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum169 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum170 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum170 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum170 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum171 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum171 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum171 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29588, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138583) =
      [(29586, 2), (29587, 2), (29588, 2)])

/-- Fully split scalar CSR row 138584, above 345479. -/
theorem row_138584 : ordinaryPi (FullData.A.row (138584 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 345479) := ⟨Elkies28.K28Q030.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138584 : Fin 149155) 345479
    Elkies28.K28Q030.datum174.translatedRoot Elkies28.K28Q030.datum175.translatedRoot Elkies28.K28Q030.datum176.translatedRoot
    Elkies28.K28Q030.datum174.exponent Elkies28.K28Q030.datum175.exponent Elkies28.K28Q030.datum176.exponent
    Elkies28.K28Q030.datum174.root Elkies28.K28Q030.datum175.root Elkies28.K28Q030.datum176.root
    29591 29592 29593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum174 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum174 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum175 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum175 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum176 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum176 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum176 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138584) =
      [(29591, 2), (29592, 2), (29593, 2)])

/-- Fully split scalar CSR row 138585, above 345581. -/
theorem row_138585 : ordinaryPi (FullData.A.row (138585 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 345581) := ⟨Elkies28.K28Q030.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138585 : Fin 149155) 345581
    Elkies28.K28Q030.datum181.translatedRoot Elkies28.K28Q030.datum182.translatedRoot Elkies28.K28Q030.datum183.translatedRoot
    Elkies28.K28Q030.datum181.exponent Elkies28.K28Q030.datum182.exponent Elkies28.K28Q030.datum183.exponent
    Elkies28.K28Q030.datum181.root Elkies28.K28Q030.datum182.root Elkies28.K28Q030.datum183.root
    29598 29599 29600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum181 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum181 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum182 ∈ Elkies28.K28C147.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum182 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum183 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum183 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138585) =
      [(29598, 2), (29599, 2), (29600, 2)])

/-- Fully split scalar CSR row 138586, above 345601. -/
theorem row_138586 : ordinaryPi (FullData.A.row (138586 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 345601) := ⟨Elkies28.K28Q030.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138586 : Fin 149155) 345601
    Elkies28.K28Q030.datum184.translatedRoot Elkies28.K28Q030.datum185.translatedRoot Elkies28.K28Q030.datum186.translatedRoot
    Elkies28.K28Q030.datum184.exponent Elkies28.K28Q030.datum185.exponent Elkies28.K28Q030.datum186.exponent
    Elkies28.K28Q030.datum184.root Elkies28.K28Q030.datum185.root Elkies28.K28Q030.datum186.root
    29601 29602 29603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum184 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum184 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum184 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum185 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum185 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum185 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum186 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum186 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum186 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138586) =
      [(29601, 2), (29602, 2), (29603, 2)])

/-- Fully split scalar CSR row 138587, above 345607. -/
theorem row_138587 : ordinaryPi (FullData.A.row (138587 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 345607) := ⟨Elkies28.K28Q030.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138587 : Fin 149155) 345607
    Elkies28.K28Q030.datum187.translatedRoot Elkies28.K28Q030.datum188.translatedRoot Elkies28.K28Q030.datum189.translatedRoot
    Elkies28.K28Q030.datum187.exponent Elkies28.K28Q030.datum188.exponent Elkies28.K28Q030.datum189.exponent
    Elkies28.K28Q030.datum187.root Elkies28.K28Q030.datum188.root Elkies28.K28Q030.datum189.root
    29604 29605 29606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum187 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum187 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum187 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum188 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum188 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum188 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum189 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum189 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138587) =
      [(29604, 2), (29605, 2), (29606, 2)])

/-- Fully split scalar CSR row 138588, above 345659. -/
theorem row_138588 : ordinaryPi (FullData.A.row (138588 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 345659) := ⟨Elkies28.K28Q030.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138588 : Fin 149155) 345659
    Elkies28.K28Q030.datum190.translatedRoot Elkies28.K28Q030.datum191.translatedRoot Elkies28.K28Q030.datum192.translatedRoot
    Elkies28.K28Q030.datum190.exponent Elkies28.K28Q030.datum191.exponent Elkies28.K28Q030.datum192.exponent
    Elkies28.K28Q030.datum190.root Elkies28.K28Q030.datum191.root Elkies28.K28Q030.datum192.root
    29607 29608 29609
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum190 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum190 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum190 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum191 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum191 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum191 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum192 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum192 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum192 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29609, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138588) =
      [(29607, 2), (29608, 2), (29609, 2)])

/-- Fully split scalar CSR row 138589, above 345701. -/
theorem row_138589 : ordinaryPi (FullData.A.row (138589 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 345701) := ⟨Elkies28.K28Q030.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138589 : Fin 149155) 345701
    Elkies28.K28Q030.datum195.translatedRoot Elkies28.K28Q030.datum196.translatedRoot Elkies28.K28Q030.datum197.translatedRoot
    Elkies28.K28Q030.datum195.exponent Elkies28.K28Q030.datum196.exponent Elkies28.K28Q030.datum197.exponent
    Elkies28.K28Q030.datum195.root Elkies28.K28Q030.datum196.root Elkies28.K28Q030.datum197.root
    29612 29613 29614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum195 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum195 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum195 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum196 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum196 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum196 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum197 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum197 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum197 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138589) =
      [(29612, 2), (29613, 2), (29614, 2)])

/-- Fully split scalar CSR row 138590, above 345727. -/
theorem row_138590 : ordinaryPi (FullData.A.row (138590 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 345727) := ⟨Elkies28.K28Q030.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138590 : Fin 149155) 345727
    Elkies28.K28Q030.datum199.translatedRoot Elkies28.K28Q030.datum200.translatedRoot Elkies28.K28Q030.datum201.translatedRoot
    Elkies28.K28Q030.datum199.exponent Elkies28.K28Q030.datum200.exponent Elkies28.K28Q030.datum201.exponent
    Elkies28.K28Q030.datum199.root Elkies28.K28Q030.datum200.root Elkies28.K28Q030.datum201.root
    29616 29617 29618
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum199 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum199 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum199 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum200 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum200 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum201 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum201 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29618, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138590) =
      [(29616, 2), (29617, 2), (29618, 2)])

/-- Fully split scalar CSR row 138591, above 345769. -/
theorem row_138591 : ordinaryPi (FullData.A.row (138591 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 345769) := ⟨Elkies28.K28Q030.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138591 : Fin 149155) 345769
    Elkies28.K28Q030.datum205.translatedRoot Elkies28.K28Q030.datum206.translatedRoot Elkies28.K28Q030.datum207.translatedRoot
    Elkies28.K28Q030.datum205.exponent Elkies28.K28Q030.datum206.exponent Elkies28.K28Q030.datum207.exponent
    Elkies28.K28Q030.datum205.root Elkies28.K28Q030.datum206.root Elkies28.K28Q030.datum207.root
    29622 29623 29624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum205 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum205 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum205 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum206 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum206 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum207 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum207 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138591) =
      [(29622, 2), (29623, 2), (29624, 2)])

/-- Fully split scalar CSR row 138592, above 345881. -/
theorem row_138592 : ordinaryPi (FullData.A.row (138592 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 345881) := ⟨Elkies28.K28Q030.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138592 : Fin 149155) 345881
    Elkies28.K28Q030.datum212.translatedRoot Elkies28.K28Q030.datum213.translatedRoot Elkies28.K28Q030.datum214.translatedRoot
    Elkies28.K28Q030.datum212.exponent Elkies28.K28Q030.datum213.exponent Elkies28.K28Q030.datum214.exponent
    Elkies28.K28Q030.datum212.root Elkies28.K28Q030.datum213.root Elkies28.K28Q030.datum214.root
    29629 29630 29631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum212 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum212 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum213 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum213 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum214 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum214 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138592) =
      [(29629, 2), (29630, 2), (29631, 2)])

/-- Fully split scalar CSR row 138593, above 345887. -/
theorem row_138593 : ordinaryPi (FullData.A.row (138593 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 345887) := ⟨Elkies28.K28Q030.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138593 : Fin 149155) 345887
    Elkies28.K28Q030.datum215.translatedRoot Elkies28.K28Q030.datum216.translatedRoot Elkies28.K28Q030.datum217.translatedRoot
    Elkies28.K28Q030.datum215.exponent Elkies28.K28Q030.datum216.exponent Elkies28.K28Q030.datum217.exponent
    Elkies28.K28Q030.datum215.root Elkies28.K28Q030.datum216.root Elkies28.K28Q030.datum217.root
    29632 29633 29634
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum215 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum215 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum216 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum216 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum216 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum217 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum217 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29634, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138593) =
      [(29632, 2), (29633, 2), (29634, 2)])

/-- Fully split scalar CSR row 138594, above 346051. -/
theorem row_138594 : ordinaryPi (FullData.A.row (138594 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 346051) := ⟨Elkies28.K28Q030.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138594 : Fin 149155) 346051
    Elkies28.K28Q030.datum222.translatedRoot Elkies28.K28Q030.datum223.translatedRoot Elkies28.K28Q030.datum224.translatedRoot
    Elkies28.K28Q030.datum222.exponent Elkies28.K28Q030.datum223.exponent Elkies28.K28Q030.datum224.exponent
    Elkies28.K28Q030.datum222.root Elkies28.K28Q030.datum223.root Elkies28.K28Q030.datum224.root
    29639 29640 29641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum222 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum222 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum223 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum223 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum224 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum224 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138594) =
      [(29639, 2), (29640, 2), (29641, 2)])

/-- Fully split scalar CSR row 138595, above 346187. -/
theorem row_138595 : ordinaryPi (FullData.A.row (138595 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 346187) := ⟨Elkies28.K28Q030.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138595 : Fin 149155) 346187
    Elkies28.K28Q030.datum232.translatedRoot Elkies28.K28Q030.datum233.translatedRoot Elkies28.K28Q030.datum234.translatedRoot
    Elkies28.K28Q030.datum232.exponent Elkies28.K28Q030.datum233.exponent Elkies28.K28Q030.datum234.exponent
    Elkies28.K28Q030.datum232.root Elkies28.K28Q030.datum233.root Elkies28.K28Q030.datum234.root
    29649 29650 29651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum232 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum232 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum232 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum233 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum233 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum233 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum234 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum234 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138595) =
      [(29649, 2), (29650, 2), (29651, 2)])

/-- Fully split scalar CSR row 138596, above 346349. -/
theorem row_138596 : ordinaryPi (FullData.A.row (138596 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 346349) := ⟨Elkies28.K28Q030.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138596 : Fin 149155) 346349
    Elkies28.K28Q030.datum244.translatedRoot Elkies28.K28Q030.datum245.translatedRoot Elkies28.K28Q030.datum246.translatedRoot
    Elkies28.K28Q030.datum244.exponent Elkies28.K28Q030.datum245.exponent Elkies28.K28Q030.datum246.exponent
    Elkies28.K28Q030.datum244.root Elkies28.K28Q030.datum245.root Elkies28.K28Q030.datum246.root
    29661 29662 29663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum244 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum244 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum245 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum245 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum246 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum246 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum246 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138596) =
      [(29661, 2), (29662, 2), (29663, 2)])

/-- Fully split scalar CSR row 138597, above 346417. -/
theorem row_138597 : ordinaryPi (FullData.A.row (138597 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 346417) := ⟨Elkies28.K28Q030.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138597 : Fin 149155) 346417
    Elkies28.K28Q030.datum252.translatedRoot Elkies28.K28Q030.datum253.translatedRoot Elkies28.K28Q030.datum254.translatedRoot
    Elkies28.K28Q030.datum252.exponent Elkies28.K28Q030.datum253.exponent Elkies28.K28Q030.datum254.exponent
    Elkies28.K28Q030.datum252.root Elkies28.K28Q030.datum253.root Elkies28.K28Q030.datum254.root
    29669 29670 29671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum252 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum252 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum253 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum253 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum254 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum254 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138597) =
      [(29669, 2), (29670, 2), (29671, 2)])

/-- Fully split scalar CSR row 138598, above 346469. -/
theorem row_138598 : ordinaryPi (FullData.A.row (138598 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 346469) := ⟨Elkies28.K28Q030.datum258.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138598 : Fin 149155) 346469
    Elkies28.K28Q030.datum258.translatedRoot Elkies28.K28Q030.datum259.translatedRoot Elkies28.K28Q030.datum260.translatedRoot
    Elkies28.K28Q030.datum258.exponent Elkies28.K28Q030.datum259.exponent Elkies28.K28Q030.datum260.exponent
    Elkies28.K28Q030.datum258.root Elkies28.K28Q030.datum259.root Elkies28.K28Q030.datum260.root
    29675 29676 29677
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum258 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum258 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum259 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum259 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum259 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum260 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum260 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum260 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29677, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138598) =
      [(29675, 2), (29676, 2), (29677, 2)])

/-- Fully split scalar CSR row 138599, above 346553. -/
theorem row_138599 : ordinaryPi (FullData.A.row (138599 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 346553) := ⟨Elkies28.K28Q030.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138599 : Fin 149155) 346553
    Elkies28.K28Q030.datum263.translatedRoot Elkies28.K28Q030.datum264.translatedRoot Elkies28.K28Q030.datum265.translatedRoot
    Elkies28.K28Q030.datum263.exponent Elkies28.K28Q030.datum264.exponent Elkies28.K28Q030.datum265.exponent
    Elkies28.K28Q030.datum263.root Elkies28.K28Q030.datum264.root Elkies28.K28Q030.datum265.root
    29680 29681 29682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum263 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum263 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum263 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum264 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum264 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum264 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum265 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum265 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138599) =
      [(29680, 2), (29681, 2), (29682, 2)])

/-- Fully split scalar CSR row 138600, above 346559. -/
theorem row_138600 : ordinaryPi (FullData.A.row (138600 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 346559) := ⟨Elkies28.K28Q030.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138600 : Fin 149155) 346559
    Elkies28.K28Q030.datum266.translatedRoot Elkies28.K28Q030.datum267.translatedRoot Elkies28.K28Q030.datum268.translatedRoot
    Elkies28.K28Q030.datum266.exponent Elkies28.K28Q030.datum267.exponent Elkies28.K28Q030.datum268.exponent
    Elkies28.K28Q030.datum266.root Elkies28.K28Q030.datum267.root Elkies28.K28Q030.datum268.root
    29683 29684 29685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum266 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum266 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum266 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum267 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum267 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum267 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum268 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum268 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum268 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138600) =
      [(29683, 2), (29684, 2), (29685, 2)])

/-- Fully split scalar CSR row 138601, above 346589. -/
theorem row_138601 : ordinaryPi (FullData.A.row (138601 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 346589) := ⟨Elkies28.K28Q030.datum270.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138601 : Fin 149155) 346589
    Elkies28.K28Q030.datum270.translatedRoot Elkies28.K28Q030.datum271.translatedRoot Elkies28.K28Q030.datum272.translatedRoot
    Elkies28.K28Q030.datum270.exponent Elkies28.K28Q030.datum271.exponent Elkies28.K28Q030.datum272.exponent
    Elkies28.K28Q030.datum270.root Elkies28.K28Q030.datum271.root Elkies28.K28Q030.datum272.root
    29687 29688 29689
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum270 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum270 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum270 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum271 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum271 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum272 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum272 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29689, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138601) =
      [(29687, 2), (29688, 2), (29689, 2)])

/-- Fully split scalar CSR row 138602, above 346793. -/
theorem row_138602 : ordinaryPi (FullData.A.row (138602 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 346793) := ⟨Elkies28.K28Q030.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138602 : Fin 149155) 346793
    Elkies28.K28Q030.datum282.translatedRoot Elkies28.K28Q030.datum283.translatedRoot Elkies28.K28Q030.datum284.translatedRoot
    Elkies28.K28Q030.datum282.exponent Elkies28.K28Q030.datum283.exponent Elkies28.K28Q030.datum284.exponent
    Elkies28.K28Q030.datum282.root Elkies28.K28Q030.datum283.root Elkies28.K28Q030.datum284.root
    29699 29700 29701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum282 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum282 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum282 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum283 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum283 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum283 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum284 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum284 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum284 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138602) =
      [(29699, 2), (29700, 2), (29701, 2)])

/-- Fully split scalar CSR row 138603, above 346903. -/
theorem row_138603 : ordinaryPi (FullData.A.row (138603 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 346903) := ⟨Elkies28.K28Q030.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138603 : Fin 149155) 346903
    Elkies28.K28Q030.datum289.translatedRoot Elkies28.K28Q030.datum290.translatedRoot Elkies28.K28Q030.datum291.translatedRoot
    Elkies28.K28Q030.datum289.exponent Elkies28.K28Q030.datum290.exponent Elkies28.K28Q030.datum291.exponent
    Elkies28.K28Q030.datum289.root Elkies28.K28Q030.datum290.root Elkies28.K28Q030.datum291.root
    29706 29707 29708
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum289 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum289 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum289 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum290 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum290 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum290 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum291 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum291 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29708, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138603) =
      [(29706, 2), (29707, 2), (29708, 2)])

/-- Fully split scalar CSR row 138604, above 346963. -/
theorem row_138604 : ordinaryPi (FullData.A.row (138604 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 346963) := ⟨Elkies28.K28Q030.datum295.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138604 : Fin 149155) 346963
    Elkies28.K28Q030.datum295.translatedRoot Elkies28.K28Q030.datum296.translatedRoot Elkies28.K28Q030.datum297.translatedRoot
    Elkies28.K28Q030.datum295.exponent Elkies28.K28Q030.datum296.exponent Elkies28.K28Q030.datum297.exponent
    Elkies28.K28Q030.datum295.root Elkies28.K28Q030.datum296.root Elkies28.K28Q030.datum297.root
    29712 29713 29714
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum295 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum295 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum295 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum296 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum296 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum296 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum297 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum297 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum297 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29714, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138604) =
      [(29712, 2), (29713, 2), (29714, 2)])

/-- Fully split scalar CSR row 138605, above 347299. -/
theorem row_138605 : ordinaryPi (FullData.A.row (138605 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347299) := ⟨Elkies28.K28Q030.datum316.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138605 : Fin 149155) 347299
    Elkies28.K28Q030.datum316.translatedRoot Elkies28.K28Q030.datum317.translatedRoot Elkies28.K28Q030.datum318.translatedRoot
    Elkies28.K28Q030.datum316.exponent Elkies28.K28Q030.datum317.exponent Elkies28.K28Q030.datum318.exponent
    Elkies28.K28Q030.datum316.root Elkies28.K28Q030.datum317.root Elkies28.K28Q030.datum318.root
    29733 29734 29735
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum316 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum316 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum316 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum317 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum317 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum318 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum318 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29735, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138605) =
      [(29733, 2), (29734, 2), (29735, 2)])

/-- Fully split scalar CSR row 138606, above 347317. -/
theorem row_138606 : ordinaryPi (FullData.A.row (138606 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347317) := ⟨Elkies28.K28Q030.datum319.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138606 : Fin 149155) 347317
    Elkies28.K28Q030.datum319.translatedRoot Elkies28.K28Q030.datum320.translatedRoot Elkies28.K28Q030.datum321.translatedRoot
    Elkies28.K28Q030.datum319.exponent Elkies28.K28Q030.datum320.exponent Elkies28.K28Q030.datum321.exponent
    Elkies28.K28Q030.datum319.root Elkies28.K28Q030.datum320.root Elkies28.K28Q030.datum321.root
    29736 29737 29738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum319 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum319 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum320 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum320 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum320 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum321 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum321 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum321 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138606) =
      [(29736, 2), (29737, 2), (29738, 2)])

/-- Fully split scalar CSR row 138607, above 347411. -/
theorem row_138607 : ordinaryPi (FullData.A.row (138607 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347411) := ⟨Elkies28.K28Q030.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138607 : Fin 149155) 347411
    Elkies28.K28Q030.datum326.translatedRoot Elkies28.K28Q030.datum327.translatedRoot Elkies28.K28Q030.datum328.translatedRoot
    Elkies28.K28Q030.datum326.exponent Elkies28.K28Q030.datum327.exponent Elkies28.K28Q030.datum328.exponent
    Elkies28.K28Q030.datum326.root Elkies28.K28Q030.datum327.root Elkies28.K28Q030.datum328.root
    29743 29744 29745
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum326 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum326 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum326 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum327 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum327 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum327 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum328 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum328 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29745, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138607) =
      [(29743, 2), (29744, 2), (29745, 2)])

/-- Fully split scalar CSR row 138608, above 347489. -/
theorem row_138608 : ordinaryPi (FullData.A.row (138608 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347489) := ⟨Elkies28.K28Q030.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138608 : Fin 149155) 347489
    Elkies28.K28Q030.datum329.translatedRoot Elkies28.K28Q030.datum330.translatedRoot Elkies28.K28Q030.datum331.translatedRoot
    Elkies28.K28Q030.datum329.exponent Elkies28.K28Q030.datum330.exponent Elkies28.K28Q030.datum331.exponent
    Elkies28.K28Q030.datum329.root Elkies28.K28Q030.datum330.root Elkies28.K28Q030.datum331.root
    29746 29747 29748
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum329 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum329 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum330 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum330 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum331 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum331 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum331 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29748, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138608) =
      [(29746, 2), (29747, 2), (29748, 2)])

/-- Fully split scalar CSR row 138609, above 347513. -/
theorem row_138609 : ordinaryPi (FullData.A.row (138609 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347513) := ⟨Elkies28.K28Q030.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138609 : Fin 149155) 347513
    Elkies28.K28Q030.datum333.translatedRoot Elkies28.K28Q030.datum334.translatedRoot Elkies28.K28Q030.datum335.translatedRoot
    Elkies28.K28Q030.datum333.exponent Elkies28.K28Q030.datum334.exponent Elkies28.K28Q030.datum335.exponent
    Elkies28.K28Q030.datum333.root Elkies28.K28Q030.datum334.root Elkies28.K28Q030.datum335.root
    29750 29751 29752
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum333 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum333 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum334 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum334 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum335 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum335 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29752, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138609) =
      [(29750, 2), (29751, 2), (29752, 2)])

/-- Fully split scalar CSR row 138610, above 347519. -/
theorem row_138610 : ordinaryPi (FullData.A.row (138610 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347519) := ⟨Elkies28.K28Q030.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138610 : Fin 149155) 347519
    Elkies28.K28Q030.datum336.translatedRoot Elkies28.K28Q030.datum337.translatedRoot Elkies28.K28Q030.datum338.translatedRoot
    Elkies28.K28Q030.datum336.exponent Elkies28.K28Q030.datum337.exponent Elkies28.K28Q030.datum338.exponent
    Elkies28.K28Q030.datum336.root Elkies28.K28Q030.datum337.root Elkies28.K28Q030.datum338.root
    29753 29754 29755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum336 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum336 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum337 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum337 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum338 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum338 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum338 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138610) =
      [(29753, 2), (29754, 2), (29755, 2)])

/-- Fully split scalar CSR row 138611, above 347539. -/
theorem row_138611 : ordinaryPi (FullData.A.row (138611 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347539) := ⟨Elkies28.K28Q030.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138611 : Fin 149155) 347539
    Elkies28.K28Q030.datum340.translatedRoot Elkies28.K28Q030.datum341.translatedRoot Elkies28.K28Q030.datum342.translatedRoot
    Elkies28.K28Q030.datum340.exponent Elkies28.K28Q030.datum341.exponent Elkies28.K28Q030.datum342.exponent
    Elkies28.K28Q030.datum340.root Elkies28.K28Q030.datum341.root Elkies28.K28Q030.datum342.root
    29757 29758 29759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum340 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum340 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum340 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum341 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum341 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum341 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum342 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum342 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum342 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138611) =
      [(29757, 2), (29758, 2), (29759, 2)])

/-- Fully split scalar CSR row 138612, above 347591. -/
theorem row_138612 : ordinaryPi (FullData.A.row (138612 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347591) := ⟨Elkies28.K28Q030.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138612 : Fin 149155) 347591
    Elkies28.K28Q030.datum343.translatedRoot Elkies28.K28Q030.datum344.translatedRoot Elkies28.K28Q030.datum345.translatedRoot
    Elkies28.K28Q030.datum343.exponent Elkies28.K28Q030.datum344.exponent Elkies28.K28Q030.datum345.exponent
    Elkies28.K28Q030.datum343.root Elkies28.K28Q030.datum344.root Elkies28.K28Q030.datum345.root
    29760 29761 29762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum343 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum343 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum344 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum344 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum345 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum345 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138612) =
      [(29760, 2), (29761, 2), (29762, 2)])

/-- Fully split scalar CSR row 138613, above 347729. -/
theorem row_138613 : ordinaryPi (FullData.A.row (138613 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347729) := ⟨Elkies28.K28Q030.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138613 : Fin 149155) 347729
    Elkies28.K28Q030.datum350.translatedRoot Elkies28.K28Q030.datum351.translatedRoot Elkies28.K28Q030.datum352.translatedRoot
    Elkies28.K28Q030.datum350.exponent Elkies28.K28Q030.datum351.exponent Elkies28.K28Q030.datum352.exponent
    Elkies28.K28Q030.datum350.root Elkies28.K28Q030.datum351.root Elkies28.K28Q030.datum352.root
    29767 29768 29769
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum350 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum350 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum351 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum351 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum351 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum352 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum352 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29769, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138613) =
      [(29767, 2), (29768, 2), (29769, 2)])

/-- Fully split scalar CSR row 138614, above 347747. -/
theorem row_138614 : ordinaryPi (FullData.A.row (138614 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347747) := ⟨Elkies28.K28Q030.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138614 : Fin 149155) 347747
    Elkies28.K28Q030.datum353.translatedRoot Elkies28.K28Q030.datum354.translatedRoot Elkies28.K28Q030.datum355.translatedRoot
    Elkies28.K28Q030.datum353.exponent Elkies28.K28Q030.datum354.exponent Elkies28.K28Q030.datum355.exponent
    Elkies28.K28Q030.datum353.root Elkies28.K28Q030.datum354.root Elkies28.K28Q030.datum355.root
    29770 29771 29772
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum353 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum353 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum353 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum354 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum354 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum354 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum355 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum355 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29772, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138614) =
      [(29770, 2), (29771, 2), (29772, 2)])

/-- Fully split scalar CSR row 138615, above 347773. -/
theorem row_138615 : ordinaryPi (FullData.A.row (138615 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347773) := ⟨Elkies28.K28Q030.datum357.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138615 : Fin 149155) 347773
    Elkies28.K28Q030.datum357.translatedRoot Elkies28.K28Q030.datum358.translatedRoot Elkies28.K28Q030.datum359.translatedRoot
    Elkies28.K28Q030.datum357.exponent Elkies28.K28Q030.datum358.exponent Elkies28.K28Q030.datum359.exponent
    Elkies28.K28Q030.datum357.root Elkies28.K28Q030.datum358.root Elkies28.K28Q030.datum359.root
    29774 29775 29776
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum357 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum357 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum357 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum358 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum358 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum358 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum359 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum359 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29776, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138615) =
      [(29774, 2), (29775, 2), (29776, 2)])

/-- Fully split scalar CSR row 138616, above 347821. -/
theorem row_138616 : ordinaryPi (FullData.A.row (138616 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347821) := ⟨Elkies28.K28Q030.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138616 : Fin 149155) 347821
    Elkies28.K28Q030.datum362.translatedRoot Elkies28.K28Q030.datum363.translatedRoot Elkies28.K28Q030.datum364.translatedRoot
    Elkies28.K28Q030.datum362.exponent Elkies28.K28Q030.datum363.exponent Elkies28.K28Q030.datum364.exponent
    Elkies28.K28Q030.datum362.root Elkies28.K28Q030.datum363.root Elkies28.K28Q030.datum364.root
    29779 29780 29781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum362 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum362 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum362 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum363 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum363 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum363 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum364 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum364 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum364 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138616) =
      [(29779, 2), (29780, 2), (29781, 2)])

/-- Fully split scalar CSR row 138617, above 347929. -/
theorem row_138617 : ordinaryPi (FullData.A.row (138617 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347929) := ⟨Elkies28.K28Q030.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138617 : Fin 149155) 347929
    Elkies28.K28Q030.datum369.translatedRoot Elkies28.K28Q030.datum370.translatedRoot Elkies28.K28Q030.datum371.translatedRoot
    Elkies28.K28Q030.datum369.exponent Elkies28.K28Q030.datum370.exponent Elkies28.K28Q030.datum371.exponent
    Elkies28.K28Q030.datum369.root Elkies28.K28Q030.datum370.root Elkies28.K28Q030.datum371.root
    29786 29787 29788
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum369 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum369 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum369 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum370 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum370 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum370 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum371 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum371 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29788, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138617) =
      [(29786, 2), (29787, 2), (29788, 2)])

/-- Fully split scalar CSR row 138618, above 347933. -/
theorem row_138618 : ordinaryPi (FullData.A.row (138618 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347933) := ⟨Elkies28.K28Q030.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138618 : Fin 149155) 347933
    Elkies28.K28Q030.datum372.translatedRoot Elkies28.K28Q030.datum373.translatedRoot Elkies28.K28Q030.datum374.translatedRoot
    Elkies28.K28Q030.datum372.exponent Elkies28.K28Q030.datum373.exponent Elkies28.K28Q030.datum374.exponent
    Elkies28.K28Q030.datum372.root Elkies28.K28Q030.datum373.root Elkies28.K28Q030.datum374.root
    29789 29790 29791
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum372 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum372 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum373 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum373 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum374 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum374 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum374 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29791, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138618) =
      [(29789, 2), (29790, 2), (29791, 2)])

/-- Fully split scalar CSR row 138619, above 347989. -/
theorem row_138619 : ordinaryPi (FullData.A.row (138619 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347989) := ⟨Elkies28.K28Q030.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138619 : Fin 149155) 347989
    Elkies28.K28Q030.datum379.translatedRoot Elkies28.K28Q030.datum380.translatedRoot Elkies28.K28Q030.datum381.translatedRoot
    Elkies28.K28Q030.datum379.exponent Elkies28.K28Q030.datum380.exponent Elkies28.K28Q030.datum381.exponent
    Elkies28.K28Q030.datum379.root Elkies28.K28Q030.datum380.root Elkies28.K28Q030.datum381.root
    29796 29797 29798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum379 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum379 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum379 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum380 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum380 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum380 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum381 ∈ Elkies28.K28C148.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum381 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138619) =
      [(29796, 2), (29797, 2), (29798, 2)])

/-- Fully split scalar CSR row 138620, above 348077. -/
theorem row_138620 : ordinaryPi (FullData.A.row (138620 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 348077) := ⟨Elkies28.K28Q030.datum387.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138620 : Fin 149155) 348077
    Elkies28.K28Q030.datum387.translatedRoot Elkies28.K28Q030.datum388.translatedRoot Elkies28.K28Q030.datum389.translatedRoot
    Elkies28.K28Q030.datum387.exponent Elkies28.K28Q030.datum388.exponent Elkies28.K28Q030.datum389.exponent
    Elkies28.K28Q030.datum387.root Elkies28.K28Q030.datum388.root Elkies28.K28Q030.datum389.root
    29804 29805 29806
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum387 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum387 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum387 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum388 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum388 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum388 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum389 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum389 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29806, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138620) =
      [(29804, 2), (29805, 2), (29806, 2)])

/-- Fully split scalar CSR row 138621, above 348259. -/
theorem row_138621 : ordinaryPi (FullData.A.row (138621 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 348259) := ⟨Elkies28.K28Q030.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138621 : Fin 149155) 348259
    Elkies28.K28Q030.datum399.translatedRoot Elkies28.K28Q031.datum000.translatedRoot Elkies28.K28Q031.datum001.translatedRoot
    Elkies28.K28Q030.datum399.exponent Elkies28.K28Q031.datum000.exponent Elkies28.K28Q031.datum001.exponent
    Elkies28.K28Q030.datum399.root Elkies28.K28Q031.datum000.root Elkies28.K28Q031.datum001.root
    29816 29817 29818
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum399 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum399 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum000 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum000 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum000 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum001 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum001 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum001 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29818, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138621) =
      [(29816, 2), (29817, 2), (29818, 2)])

/-- Fully split scalar CSR row 138622, above 348431. -/
theorem row_138622 : ordinaryPi (FullData.A.row (138622 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 348431) := ⟨Elkies28.K28Q031.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138622 : Fin 149155) 348431
    Elkies28.K28Q031.datum010.translatedRoot Elkies28.K28Q031.datum011.translatedRoot Elkies28.K28Q031.datum012.translatedRoot
    Elkies28.K28Q031.datum010.exponent Elkies28.K28Q031.datum011.exponent Elkies28.K28Q031.datum012.exponent
    Elkies28.K28Q031.datum010.root Elkies28.K28Q031.datum011.root Elkies28.K28Q031.datum012.root
    29827 29828 29829
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum010 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum010 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum010 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum011 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum011 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum011 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum012 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum012 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29829, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138622) =
      [(29827, 2), (29828, 2), (29829, 2)])

/-- Fully split scalar CSR row 138623, above 348433. -/
theorem row_138623 : ordinaryPi (FullData.A.row (138623 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 348433) := ⟨Elkies28.K28Q031.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138623 : Fin 149155) 348433
    Elkies28.K28Q031.datum013.translatedRoot Elkies28.K28Q031.datum014.translatedRoot Elkies28.K28Q031.datum015.translatedRoot
    Elkies28.K28Q031.datum013.exponent Elkies28.K28Q031.datum014.exponent Elkies28.K28Q031.datum015.exponent
    Elkies28.K28Q031.datum013.root Elkies28.K28Q031.datum014.root Elkies28.K28Q031.datum015.root
    29830 29831 29832
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum013 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum013 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum014 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum014 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum015 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum015 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum015 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29832, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138623) =
      [(29830, 2), (29831, 2), (29832, 2)])

/-- Fully split scalar CSR row 138624, above 348463. -/
theorem row_138624 : ordinaryPi (FullData.A.row (138624 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 348463) := ⟨Elkies28.K28Q031.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138624 : Fin 149155) 348463
    Elkies28.K28Q031.datum018.translatedRoot Elkies28.K28Q031.datum019.translatedRoot Elkies28.K28Q031.datum020.translatedRoot
    Elkies28.K28Q031.datum018.exponent Elkies28.K28Q031.datum019.exponent Elkies28.K28Q031.datum020.exponent
    Elkies28.K28Q031.datum018.root Elkies28.K28Q031.datum019.root Elkies28.K28Q031.datum020.root
    29835 29836 29837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum018 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum018 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum018 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum019 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum019 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum019 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum020 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum020 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138624) =
      [(29835, 2), (29836, 2), (29837, 2)])

/-- Fully split scalar CSR row 138625, above 348883. -/
theorem row_138625 : ordinaryPi (FullData.A.row (138625 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 348883) := ⟨Elkies28.K28Q031.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138625 : Fin 149155) 348883
    Elkies28.K28Q031.datum042.translatedRoot Elkies28.K28Q031.datum043.translatedRoot Elkies28.K28Q031.datum044.translatedRoot
    Elkies28.K28Q031.datum042.exponent Elkies28.K28Q031.datum043.exponent Elkies28.K28Q031.datum044.exponent
    Elkies28.K28Q031.datum042.root Elkies28.K28Q031.datum043.root Elkies28.K28Q031.datum044.root
    29859 29860 29861
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum042 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum042 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum042 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum043 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum043 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum043 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum044 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum044 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum044 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29861, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138625) =
      [(29859, 2), (29860, 2), (29861, 2)])

/-- Fully split scalar CSR row 138626, above 349007. -/
theorem row_138626 : ordinaryPi (FullData.A.row (138626 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 349007) := ⟨Elkies28.K28Q031.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138626 : Fin 149155) 349007
    Elkies28.K28Q031.datum048.translatedRoot Elkies28.K28Q031.datum049.translatedRoot Elkies28.K28Q031.datum050.translatedRoot
    Elkies28.K28Q031.datum048.exponent Elkies28.K28Q031.datum049.exponent Elkies28.K28Q031.datum050.exponent
    Elkies28.K28Q031.datum048.root Elkies28.K28Q031.datum049.root Elkies28.K28Q031.datum050.root
    29865 29866 29867
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum048 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum048 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum049 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum049 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum049 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum050 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum050 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum050 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29867, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138626) =
      [(29865, 2), (29866, 2), (29867, 2)])

/-- Fully split scalar CSR row 138627, above 349081. -/
theorem row_138627 : ordinaryPi (FullData.A.row (138627 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 349081) := ⟨Elkies28.K28Q031.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138627 : Fin 149155) 349081
    Elkies28.K28Q031.datum054.translatedRoot Elkies28.K28Q031.datum055.translatedRoot Elkies28.K28Q031.datum056.translatedRoot
    Elkies28.K28Q031.datum054.exponent Elkies28.K28Q031.datum055.exponent Elkies28.K28Q031.datum056.exponent
    Elkies28.K28Q031.datum054.root Elkies28.K28Q031.datum055.root Elkies28.K28Q031.datum056.root
    29871 29872 29873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum054 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum054 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum055 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum055 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum056 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum056 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138627) =
      [(29871, 2), (29872, 2), (29873, 2)])

/-- Fully split scalar CSR row 138628, above 349187. -/
theorem row_138628 : ordinaryPi (FullData.A.row (138628 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 349187) := ⟨Elkies28.K28Q031.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138628 : Fin 149155) 349187
    Elkies28.K28Q031.datum063.translatedRoot Elkies28.K28Q031.datum064.translatedRoot Elkies28.K28Q031.datum065.translatedRoot
    Elkies28.K28Q031.datum063.exponent Elkies28.K28Q031.datum064.exponent Elkies28.K28Q031.datum065.exponent
    Elkies28.K28Q031.datum063.root Elkies28.K28Q031.datum064.root Elkies28.K28Q031.datum065.root
    29880 29881 29882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum063 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum063 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum064 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum064 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum065 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum065 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138628) =
      [(29880, 2), (29881, 2), (29882, 2)])

/-- Fully split scalar CSR row 138629, above 349207. -/
theorem row_138629 : ordinaryPi (FullData.A.row (138629 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 349207) := ⟨Elkies28.K28Q031.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138629 : Fin 149155) 349207
    Elkies28.K28Q031.datum067.translatedRoot Elkies28.K28Q031.datum068.translatedRoot Elkies28.K28Q031.datum069.translatedRoot
    Elkies28.K28Q031.datum067.exponent Elkies28.K28Q031.datum068.exponent Elkies28.K28Q031.datum069.exponent
    Elkies28.K28Q031.datum067.root Elkies28.K28Q031.datum068.root Elkies28.K28Q031.datum069.root
    29884 29885 29886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum067 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum067 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum067 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum068 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum068 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum069 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum069 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138629) =
      [(29884, 2), (29885, 2), (29886, 2)])

/-- Fully split scalar CSR row 138630, above 349291. -/
theorem row_138630 : ordinaryPi (FullData.A.row (138630 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 349291) := ⟨Elkies28.K28Q031.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138630 : Fin 149155) 349291
    Elkies28.K28Q031.datum072.translatedRoot Elkies28.K28Q031.datum073.translatedRoot Elkies28.K28Q031.datum074.translatedRoot
    Elkies28.K28Q031.datum072.exponent Elkies28.K28Q031.datum073.exponent Elkies28.K28Q031.datum074.exponent
    Elkies28.K28Q031.datum072.root Elkies28.K28Q031.datum073.root Elkies28.K28Q031.datum074.root
    29889 29890 29891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum072 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum072 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum072 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum073 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum073 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum073 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum074 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum074 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum074 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138630) =
      [(29889, 2), (29890, 2), (29891, 2)])

/-- Fully split scalar CSR row 138631, above 349343. -/
theorem row_138631 : ordinaryPi (FullData.A.row (138631 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 349343) := ⟨Elkies28.K28Q031.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138631 : Fin 149155) 349343
    Elkies28.K28Q031.datum079.translatedRoot Elkies28.K28Q031.datum080.translatedRoot Elkies28.K28Q031.datum081.translatedRoot
    Elkies28.K28Q031.datum079.exponent Elkies28.K28Q031.datum080.exponent Elkies28.K28Q031.datum081.exponent
    Elkies28.K28Q031.datum079.root Elkies28.K28Q031.datum080.root Elkies28.K28Q031.datum081.root
    29896 29897 29898
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum079 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum079 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum080 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum080 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum081 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum081 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum081 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29898, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138631) =
      [(29896, 2), (29897, 2), (29898, 2)])

/-- Fully split scalar CSR row 138632, above 349409. -/
theorem row_138632 : ordinaryPi (FullData.A.row (138632 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 349409) := ⟨Elkies28.K28Q031.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138632 : Fin 149155) 349409
    Elkies28.K28Q031.datum088.translatedRoot Elkies28.K28Q031.datum089.translatedRoot Elkies28.K28Q031.datum090.translatedRoot
    Elkies28.K28Q031.datum088.exponent Elkies28.K28Q031.datum089.exponent Elkies28.K28Q031.datum090.exponent
    Elkies28.K28Q031.datum088.root Elkies28.K28Q031.datum089.root Elkies28.K28Q031.datum090.root
    29905 29906 29907
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum088 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum088 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum088 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum089 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum089 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum090 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum090 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29907, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138632) =
      [(29905, 2), (29906, 2), (29907, 2)])

/-- Fully split scalar CSR row 138633, above 349471. -/
theorem row_138633 : ordinaryPi (FullData.A.row (138633 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 349471) := ⟨Elkies28.K28Q031.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138633 : Fin 149155) 349471
    Elkies28.K28Q031.datum092.translatedRoot Elkies28.K28Q031.datum093.translatedRoot Elkies28.K28Q031.datum094.translatedRoot
    Elkies28.K28Q031.datum092.exponent Elkies28.K28Q031.datum093.exponent Elkies28.K28Q031.datum094.exponent
    Elkies28.K28Q031.datum092.root Elkies28.K28Q031.datum093.root Elkies28.K28Q031.datum094.root
    29909 29910 29911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum092 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum092 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum092 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum093 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum093 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum093 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum094 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum094 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum094 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138633) =
      [(29909, 2), (29910, 2), (29911, 2)])

/-- Fully split scalar CSR row 138634, above 349477. -/
theorem row_138634 : ordinaryPi (FullData.A.row (138634 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 349477) := ⟨Elkies28.K28Q031.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138634 : Fin 149155) 349477
    Elkies28.K28Q031.datum095.translatedRoot Elkies28.K28Q031.datum096.translatedRoot Elkies28.K28Q031.datum097.translatedRoot
    Elkies28.K28Q031.datum095.exponent Elkies28.K28Q031.datum096.exponent Elkies28.K28Q031.datum097.exponent
    Elkies28.K28Q031.datum095.root Elkies28.K28Q031.datum096.root Elkies28.K28Q031.datum097.root
    29912 29913 29914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum095 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum095 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum096 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum096 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum097 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum097 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138634) =
      [(29912, 2), (29913, 2), (29914, 2)])

/-- Fully split scalar CSR row 138635, above 349801. -/
theorem row_138635 : ordinaryPi (FullData.A.row (138635 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 349801) := ⟨Elkies28.K28Q031.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138635 : Fin 149155) 349801
    Elkies28.K28Q031.datum114.translatedRoot Elkies28.K28Q031.datum115.translatedRoot Elkies28.K28Q031.datum116.translatedRoot
    Elkies28.K28Q031.datum114.exponent Elkies28.K28Q031.datum115.exponent Elkies28.K28Q031.datum116.exponent
    Elkies28.K28Q031.datum114.root Elkies28.K28Q031.datum115.root Elkies28.K28Q031.datum116.root
    29931 29932 29933
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum114 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum114 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum114 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum115 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum115 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum115 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum116 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum116 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum116 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29933, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138635) =
      [(29931, 2), (29932, 2), (29933, 2)])

/-- Fully split scalar CSR row 138636, above 349841. -/
theorem row_138636 : ordinaryPi (FullData.A.row (138636 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 349841) := ⟨Elkies28.K28Q031.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138636 : Fin 149155) 349841
    Elkies28.K28Q031.datum120.translatedRoot Elkies28.K28Q031.datum121.translatedRoot Elkies28.K28Q031.datum122.translatedRoot
    Elkies28.K28Q031.datum120.exponent Elkies28.K28Q031.datum121.exponent Elkies28.K28Q031.datum122.exponent
    Elkies28.K28Q031.datum120.root Elkies28.K28Q031.datum121.root Elkies28.K28Q031.datum122.root
    29937 29938 29939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum120 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum120 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum121 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum121 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum122 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum122 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum122 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138636) =
      [(29937, 2), (29938, 2), (29939, 2)])

/-- Fully split scalar CSR row 138637, above 349903. -/
theorem row_138637 : ordinaryPi (FullData.A.row (138637 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 349903) := ⟨Elkies28.K28Q031.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138637 : Fin 149155) 349903
    Elkies28.K28Q031.datum123.translatedRoot Elkies28.K28Q031.datum124.translatedRoot Elkies28.K28Q031.datum125.translatedRoot
    Elkies28.K28Q031.datum123.exponent Elkies28.K28Q031.datum124.exponent Elkies28.K28Q031.datum125.exponent
    Elkies28.K28Q031.datum123.root Elkies28.K28Q031.datum124.root Elkies28.K28Q031.datum125.root
    29940 29941 29942
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum123 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum123 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum123 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum124 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum124 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum124 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum125 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum125 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29942, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138637) =
      [(29940, 2), (29941, 2), (29942, 2)])

/-- Fully split scalar CSR row 138638, above 349981. -/
theorem row_138638 : ordinaryPi (FullData.A.row (138638 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 349981) := ⟨Elkies28.K28Q031.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138638 : Fin 149155) 349981
    Elkies28.K28Q031.datum132.translatedRoot Elkies28.K28Q031.datum133.translatedRoot Elkies28.K28Q031.datum134.translatedRoot
    Elkies28.K28Q031.datum132.exponent Elkies28.K28Q031.datum133.exponent Elkies28.K28Q031.datum134.exponent
    Elkies28.K28Q031.datum132.root Elkies28.K28Q031.datum133.root Elkies28.K28Q031.datum134.root
    29949 29950 29951
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum132 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum132 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum132 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum133 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum133 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum133 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum134 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum134 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum134 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29951, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138638) =
      [(29949, 2), (29950, 2), (29951, 2)])

/-- Fully split scalar CSR row 138639, above 350137. -/
theorem row_138639 : ordinaryPi (FullData.A.row (138639 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 350137) := ⟨Elkies28.K28Q031.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138639 : Fin 149155) 350137
    Elkies28.K28Q031.datum140.translatedRoot Elkies28.K28Q031.datum141.translatedRoot Elkies28.K28Q031.datum142.translatedRoot
    Elkies28.K28Q031.datum140.exponent Elkies28.K28Q031.datum141.exponent Elkies28.K28Q031.datum142.exponent
    Elkies28.K28Q031.datum140.root Elkies28.K28Q031.datum141.root Elkies28.K28Q031.datum142.root
    29957 29958 29959
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum140 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum140 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum141 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum141 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum141 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum142 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum142 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29959, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138639) =
      [(29957, 2), (29958, 2), (29959, 2)])

/-- Fully split scalar CSR row 138640, above 350249. -/
theorem row_138640 : ordinaryPi (FullData.A.row (138640 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 350249) := ⟨Elkies28.K28Q031.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138640 : Fin 149155) 350249
    Elkies28.K28Q031.datum146.translatedRoot Elkies28.K28Q031.datum147.translatedRoot Elkies28.K28Q031.datum148.translatedRoot
    Elkies28.K28Q031.datum146.exponent Elkies28.K28Q031.datum147.exponent Elkies28.K28Q031.datum148.exponent
    Elkies28.K28Q031.datum146.root Elkies28.K28Q031.datum147.root Elkies28.K28Q031.datum148.root
    29963 29964 29965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum146 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum146 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum147 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum147 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum147 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum148 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum148 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum148 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138640) =
      [(29963, 2), (29964, 2), (29965, 2)])

/-- Fully split scalar CSR row 138641, above 350447. -/
theorem row_138641 : ordinaryPi (FullData.A.row (138641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 350447) := ⟨Elkies28.K28Q031.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138641 : Fin 149155) 350447
    Elkies28.K28Q031.datum155.translatedRoot Elkies28.K28Q031.datum156.translatedRoot Elkies28.K28Q031.datum157.translatedRoot
    Elkies28.K28Q031.datum155.exponent Elkies28.K28Q031.datum156.exponent Elkies28.K28Q031.datum157.exponent
    Elkies28.K28Q031.datum155.root Elkies28.K28Q031.datum156.root Elkies28.K28Q031.datum157.root
    29972 29973 29974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum155 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum155 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum155 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum156 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum156 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum156 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum157 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum157 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum157 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138641) =
      [(29972, 2), (29973, 2), (29974, 2)])

/-- Fully split scalar CSR row 138642, above 350453. -/
theorem row_138642 : ordinaryPi (FullData.A.row (138642 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 350453) := ⟨Elkies28.K28Q031.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138642 : Fin 149155) 350453
    Elkies28.K28Q031.datum158.translatedRoot Elkies28.K28Q031.datum159.translatedRoot Elkies28.K28Q031.datum160.translatedRoot
    Elkies28.K28Q031.datum158.exponent Elkies28.K28Q031.datum159.exponent Elkies28.K28Q031.datum160.exponent
    Elkies28.K28Q031.datum158.root Elkies28.K28Q031.datum159.root Elkies28.K28Q031.datum160.root
    29975 29976 29977
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum158 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum158 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum158 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum159 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum159 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum159 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum160 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum160 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29977, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138642) =
      [(29975, 2), (29976, 2), (29977, 2)])

/-- Fully split scalar CSR row 138643, above 350549. -/
theorem row_138643 : ordinaryPi (FullData.A.row (138643 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 350549) := ⟨Elkies28.K28Q031.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138643 : Fin 149155) 350549
    Elkies28.K28Q031.datum163.translatedRoot Elkies28.K28Q031.datum164.translatedRoot Elkies28.K28Q031.datum165.translatedRoot
    Elkies28.K28Q031.datum163.exponent Elkies28.K28Q031.datum164.exponent Elkies28.K28Q031.datum165.exponent
    Elkies28.K28Q031.datum163.root Elkies28.K28Q031.datum164.root Elkies28.K28Q031.datum165.root
    29980 29981 29982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum163 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum163 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum163 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum164 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum164 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum164 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum165 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum165 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138643) =
      [(29980, 2), (29981, 2), (29982, 2)])

/-- Fully split scalar CSR row 138644, above 350629. -/
theorem row_138644 : ordinaryPi (FullData.A.row (138644 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 350629) := ⟨Elkies28.K28Q031.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138644 : Fin 149155) 350629
    Elkies28.K28Q031.datum169.translatedRoot Elkies28.K28Q031.datum170.translatedRoot Elkies28.K28Q031.datum171.translatedRoot
    Elkies28.K28Q031.datum169.exponent Elkies28.K28Q031.datum170.exponent Elkies28.K28Q031.datum171.exponent
    Elkies28.K28Q031.datum169.root Elkies28.K28Q031.datum170.root Elkies28.K28Q031.datum171.root
    29986 29987 29988
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum169 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum169 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum169 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum170 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum170 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum170 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum171 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum171 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum171 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29988, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138644) =
      [(29986, 2), (29987, 2), (29988, 2)])

/-- Fully split scalar CSR row 138645, above 350663. -/
theorem row_138645 : ordinaryPi (FullData.A.row (138645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 350663) := ⟨Elkies28.K28Q031.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138645 : Fin 149155) 350663
    Elkies28.K28Q031.datum173.translatedRoot Elkies28.K28Q031.datum174.translatedRoot Elkies28.K28Q031.datum175.translatedRoot
    Elkies28.K28Q031.datum173.exponent Elkies28.K28Q031.datum174.exponent Elkies28.K28Q031.datum175.exponent
    Elkies28.K28Q031.datum173.root Elkies28.K28Q031.datum174.root Elkies28.K28Q031.datum175.root
    29990 29991 29992
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum173 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum173 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum173 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum174 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum174 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum175 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum175 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29992, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138645) =
      [(29990, 2), (29991, 2), (29992, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
