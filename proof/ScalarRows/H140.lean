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
/-- Fully split scalar CSR row 147646, above 1073239. -/
theorem row_147646 : ordinaryPi (FullData.A.row (147646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073239) := ⟨Elkies28.K28Z036.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147646 : Fin 149155) 1073239
    Elkies28.K28Z036.datum321.translatedRoot Elkies28.K28Z036.datum322.translatedRoot Elkies28.K28Z036.datum323.translatedRoot
    Elkies28.K28Z036.datum321.exponent Elkies28.K28Z036.datum322.exponent Elkies28.K28Z036.datum323.exponent
    Elkies28.K28Z036.datum321.root Elkies28.K28Z036.datum322.root Elkies28.K28Z036.datum323.root
    83738 83739 83740
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum321 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum321 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum321 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum322 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum322 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum322 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum323 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum323 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum323 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83740, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147646) =
      [(83738, 2), (83739, 2), (83740, 2)])

/-- Fully split scalar CSR row 147647, above 1073263. -/
theorem row_147647 : ordinaryPi (FullData.A.row (147647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073263) := ⟨Elkies28.K28Z036.datum325.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147647 : Fin 149155) 1073263
    Elkies28.K28Z036.datum325.translatedRoot Elkies28.K28Z036.datum326.translatedRoot Elkies28.K28Z036.datum327.translatedRoot
    Elkies28.K28Z036.datum325.exponent Elkies28.K28Z036.datum326.exponent Elkies28.K28Z036.datum327.exponent
    Elkies28.K28Z036.datum325.root Elkies28.K28Z036.datum326.root Elkies28.K28Z036.datum327.root
    83742 83743 83744
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum325 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum325 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum325 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum326 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum326 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum326 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum327 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum327 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum327 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83744, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147647) =
      [(83742, 2), (83743, 2), (83744, 2)])

/-- Fully split scalar CSR row 147648, above 1073321. -/
theorem row_147648 : ordinaryPi (FullData.A.row (147648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073321) := ⟨Elkies28.K28Z036.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147648 : Fin 149155) 1073321
    Elkies28.K28Z036.datum330.translatedRoot Elkies28.K28Z036.datum331.translatedRoot Elkies28.K28Z036.datum332.translatedRoot
    Elkies28.K28Z036.datum330.exponent Elkies28.K28Z036.datum331.exponent Elkies28.K28Z036.datum332.exponent
    Elkies28.K28Z036.datum330.root Elkies28.K28Z036.datum331.root Elkies28.K28Z036.datum332.root
    83747 83748 83749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum330 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum330 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum330 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum331 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum331 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum331 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum332 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum332 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum332 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147648) =
      [(83747, 2), (83748, 2), (83749, 2)])

/-- Fully split scalar CSR row 147649, above 1073381. -/
theorem row_147649 : ordinaryPi (FullData.A.row (147649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073381) := ⟨Elkies28.K28Z036.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147649 : Fin 149155) 1073381
    Elkies28.K28Z036.datum334.translatedRoot Elkies28.K28Z036.datum335.translatedRoot Elkies28.K28Z036.datum336.translatedRoot
    Elkies28.K28Z036.datum334.exponent Elkies28.K28Z036.datum335.exponent Elkies28.K28Z036.datum336.exponent
    Elkies28.K28Z036.datum334.root Elkies28.K28Z036.datum335.root Elkies28.K28Z036.datum336.root
    83751 83752 83753
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum334 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum334 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum334 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum335 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum335 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum335 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum336 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum336 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum336 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83753, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147649) =
      [(83751, 2), (83752, 2), (83753, 2)])

/-- Fully split scalar CSR row 147650, above 1073383. -/
theorem row_147650 : ordinaryPi (FullData.A.row (147650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073383) := ⟨Elkies28.K28Z036.datum337.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147650 : Fin 149155) 1073383
    Elkies28.K28Z036.datum337.translatedRoot Elkies28.K28Z036.datum338.translatedRoot Elkies28.K28Z036.datum339.translatedRoot
    Elkies28.K28Z036.datum337.exponent Elkies28.K28Z036.datum338.exponent Elkies28.K28Z036.datum339.exponent
    Elkies28.K28Z036.datum337.root Elkies28.K28Z036.datum338.root Elkies28.K28Z036.datum339.root
    83754 83755 83756
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum337 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum337 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum337 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum338 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum338 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum338 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum339 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum339 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum339 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83756, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147650) =
      [(83754, 2), (83755, 2), (83756, 2)])

/-- Fully split scalar CSR row 147651, above 1073537. -/
theorem row_147651 : ordinaryPi (FullData.A.row (147651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073537) := ⟨Elkies28.K28Z036.datum345.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147651 : Fin 149155) 1073537
    Elkies28.K28Z036.datum345.translatedRoot Elkies28.K28Z036.datum346.translatedRoot Elkies28.K28Z036.datum347.translatedRoot
    Elkies28.K28Z036.datum345.exponent Elkies28.K28Z036.datum346.exponent Elkies28.K28Z036.datum347.exponent
    Elkies28.K28Z036.datum345.root Elkies28.K28Z036.datum346.root Elkies28.K28Z036.datum347.root
    83762 83763 83764
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum345 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum345 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum345 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum346 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum346 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum346 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum347 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum347 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum347 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83764, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147651) =
      [(83762, 2), (83763, 2), (83764, 2)])

/-- Fully split scalar CSR row 147652, above 1073627. -/
theorem row_147652 : ordinaryPi (FullData.A.row (147652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073627) := ⟨Elkies28.K28Z036.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147652 : Fin 149155) 1073627
    Elkies28.K28Z036.datum353.translatedRoot Elkies28.K28Z036.datum354.translatedRoot Elkies28.K28Z036.datum355.translatedRoot
    Elkies28.K28Z036.datum353.exponent Elkies28.K28Z036.datum354.exponent Elkies28.K28Z036.datum355.exponent
    Elkies28.K28Z036.datum353.root Elkies28.K28Z036.datum354.root Elkies28.K28Z036.datum355.root
    83770 83771 83772
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum353 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum353 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum353 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum354 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum354 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum354 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum355 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum355 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum355 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83772, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147652) =
      [(83770, 2), (83771, 2), (83772, 2)])

/-- Fully split scalar CSR row 147653, above 1073647. -/
theorem row_147653 : ordinaryPi (FullData.A.row (147653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073647) := ⟨Elkies28.K28Z036.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147653 : Fin 149155) 1073647
    Elkies28.K28Z036.datum356.translatedRoot Elkies28.K28Z036.datum357.translatedRoot Elkies28.K28Z036.datum358.translatedRoot
    Elkies28.K28Z036.datum356.exponent Elkies28.K28Z036.datum357.exponent Elkies28.K28Z036.datum358.exponent
    Elkies28.K28Z036.datum356.root Elkies28.K28Z036.datum357.root Elkies28.K28Z036.datum358.root
    83773 83774 83775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum356 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum356 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum356 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum357 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum357 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum357 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum358 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum358 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum358 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147653) =
      [(83773, 2), (83774, 2), (83775, 2)])

/-- Fully split scalar CSR row 147654, above 1073717. -/
theorem row_147654 : ordinaryPi (FullData.A.row (147654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073717) := ⟨Elkies28.K28Z036.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147654 : Fin 149155) 1073717
    Elkies28.K28Z036.datum361.translatedRoot Elkies28.K28Z036.datum362.translatedRoot Elkies28.K28Z036.datum363.translatedRoot
    Elkies28.K28Z036.datum361.exponent Elkies28.K28Z036.datum362.exponent Elkies28.K28Z036.datum363.exponent
    Elkies28.K28Z036.datum361.root Elkies28.K28Z036.datum362.root Elkies28.K28Z036.datum363.root
    83778 83779 83780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum361 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum361 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum361 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum362 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum362 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum362 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum363 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum363 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum363 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147654) =
      [(83778, 2), (83779, 2), (83780, 2)])

/-- Fully split scalar CSR row 147655, above 1073729. -/
theorem row_147655 : ordinaryPi (FullData.A.row (147655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073729) := ⟨Elkies28.K28Z036.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147655 : Fin 149155) 1073729
    Elkies28.K28Z036.datum364.translatedRoot Elkies28.K28Z036.datum365.translatedRoot Elkies28.K28Z036.datum366.translatedRoot
    Elkies28.K28Z036.datum364.exponent Elkies28.K28Z036.datum365.exponent Elkies28.K28Z036.datum366.exponent
    Elkies28.K28Z036.datum364.root Elkies28.K28Z036.datum365.root Elkies28.K28Z036.datum366.root
    83781 83782 83783
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum364 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum364 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum364 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum365 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum365 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum365 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum366 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum366 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum366 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83783, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147655) =
      [(83781, 2), (83782, 2), (83783, 2)])

/-- Fully split scalar CSR row 147656, above 1073837. -/
theorem row_147656 : ordinaryPi (FullData.A.row (147656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073837) := ⟨Elkies28.K28Z036.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147656 : Fin 149155) 1073837
    Elkies28.K28Z036.datum370.translatedRoot Elkies28.K28Z036.datum371.translatedRoot Elkies28.K28Z036.datum372.translatedRoot
    Elkies28.K28Z036.datum370.exponent Elkies28.K28Z036.datum371.exponent Elkies28.K28Z036.datum372.exponent
    Elkies28.K28Z036.datum370.root Elkies28.K28Z036.datum371.root Elkies28.K28Z036.datum372.root
    83787 83788 83789
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum370 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum370 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum370 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum371 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum371 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum371 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum372 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum372 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum372 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83789, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147656) =
      [(83787, 2), (83788, 2), (83789, 2)])

/-- Fully split scalar CSR row 147657, above 1073857. -/
theorem row_147657 : ordinaryPi (FullData.A.row (147657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073857) := ⟨Elkies28.K28Z036.datum373.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147657 : Fin 149155) 1073857
    Elkies28.K28Z036.datum373.translatedRoot Elkies28.K28Z036.datum374.translatedRoot Elkies28.K28Z036.datum375.translatedRoot
    Elkies28.K28Z036.datum373.exponent Elkies28.K28Z036.datum374.exponent Elkies28.K28Z036.datum375.exponent
    Elkies28.K28Z036.datum373.root Elkies28.K28Z036.datum374.root Elkies28.K28Z036.datum375.root
    83790 83791 83792
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum373 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum373 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum373 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum374 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum374 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum374 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum375 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum375 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum375 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83792, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147657) =
      [(83790, 2), (83791, 2), (83792, 2)])

/-- Fully split scalar CSR row 147658, above 1073881. -/
theorem row_147658 : ordinaryPi (FullData.A.row (147658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073881) := ⟨Elkies28.K28Z036.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147658 : Fin 149155) 1073881
    Elkies28.K28Z036.datum378.translatedRoot Elkies28.K28Z036.datum379.translatedRoot Elkies28.K28Z036.datum380.translatedRoot
    Elkies28.K28Z036.datum378.exponent Elkies28.K28Z036.datum379.exponent Elkies28.K28Z036.datum380.exponent
    Elkies28.K28Z036.datum378.root Elkies28.K28Z036.datum379.root Elkies28.K28Z036.datum380.root
    83795 83796 83797
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum378 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum378 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum378 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum379 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum379 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum379 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum380 ∈ Elkies28.K28C418.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum380 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum380 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83797, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147658) =
      [(83795, 2), (83796, 2), (83797, 2)])

/-- Fully split scalar CSR row 147659, above 1073951. -/
theorem row_147659 : ordinaryPi (FullData.A.row (147659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1073951) := ⟨Elkies28.K28Z036.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147659 : Fin 149155) 1073951
    Elkies28.K28Z036.datum384.translatedRoot Elkies28.K28Z036.datum385.translatedRoot Elkies28.K28Z036.datum386.translatedRoot
    Elkies28.K28Z036.datum384.exponent Elkies28.K28Z036.datum385.exponent Elkies28.K28Z036.datum386.exponent
    Elkies28.K28Z036.datum384.root Elkies28.K28Z036.datum385.root Elkies28.K28Z036.datum386.root
    83801 83802 83803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum384 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum384 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum384 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum385 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum385 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum385 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum386 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum386 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum386 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147659) =
      [(83801, 2), (83802, 2), (83803, 2)])

/-- Fully split scalar CSR row 147660, above 1074253. -/
theorem row_147660 : ordinaryPi (FullData.A.row (147660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1074253) := ⟨Elkies28.K28Z036.datum400.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147660 : Fin 149155) 1074253
    Elkies28.K28Z036.datum400.translatedRoot Elkies28.K28Z036.datum401.translatedRoot Elkies28.K28Z036.datum402.translatedRoot
    Elkies28.K28Z036.datum400.exponent Elkies28.K28Z036.datum401.exponent Elkies28.K28Z036.datum402.exponent
    Elkies28.K28Z036.datum400.root Elkies28.K28Z036.datum401.root Elkies28.K28Z036.datum402.root
    83817 83818 83819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum400 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum400 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum400 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum401 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum401 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum401 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum402 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum402 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum402 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147660) =
      [(83817, 2), (83818, 2), (83819, 2)])

/-- Fully split scalar CSR row 147661, above 1074371. -/
theorem row_147661 : ordinaryPi (FullData.A.row (147661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1074371) := ⟨Elkies28.K28Z036.datum408.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147661 : Fin 149155) 1074371
    Elkies28.K28Z036.datum408.translatedRoot Elkies28.K28Z036.datum409.translatedRoot Elkies28.K28Z036.datum410.translatedRoot
    Elkies28.K28Z036.datum408.exponent Elkies28.K28Z036.datum409.exponent Elkies28.K28Z036.datum410.exponent
    Elkies28.K28Z036.datum408.root Elkies28.K28Z036.datum409.root Elkies28.K28Z036.datum410.root
    83825 83826 83827
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum408 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum408 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum408 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum409 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum409 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum409 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum410 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum410 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum410 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83827, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147661) =
      [(83825, 2), (83826, 2), (83827, 2)])

/-- Fully split scalar CSR row 147662, above 1074389. -/
theorem row_147662 : ordinaryPi (FullData.A.row (147662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1074389) := ⟨Elkies28.K28Z036.datum413.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147662 : Fin 149155) 1074389
    Elkies28.K28Z036.datum413.translatedRoot Elkies28.K28Z036.datum414.translatedRoot Elkies28.K28Z036.datum415.translatedRoot
    Elkies28.K28Z036.datum413.exponent Elkies28.K28Z036.datum414.exponent Elkies28.K28Z036.datum415.exponent
    Elkies28.K28Z036.datum413.root Elkies28.K28Z036.datum414.root Elkies28.K28Z036.datum415.root
    83830 83831 83832
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum413 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum413 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum413 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum414 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum414 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum414 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum414 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum414 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum415 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum415 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum415 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83832, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147662) =
      [(83830, 2), (83831, 2), (83832, 2)])

/-- Fully split scalar CSR row 147663, above 1074509. -/
theorem row_147663 : ordinaryPi (FullData.A.row (147663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1074509) := ⟨Elkies28.K28Z036.datum421.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147663 : Fin 149155) 1074509
    Elkies28.K28Z036.datum421.translatedRoot Elkies28.K28Z036.datum422.translatedRoot Elkies28.K28Z036.datum423.translatedRoot
    Elkies28.K28Z036.datum421.exponent Elkies28.K28Z036.datum422.exponent Elkies28.K28Z036.datum423.exponent
    Elkies28.K28Z036.datum421.root Elkies28.K28Z036.datum422.root Elkies28.K28Z036.datum423.root
    83838 83839 83840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum421 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum421 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum421 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum422 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum422 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum422 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum423 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum423 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum423 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147663) =
      [(83838, 2), (83839, 2), (83840, 2)])

/-- Fully split scalar CSR row 147664, above 1074761. -/
theorem row_147664 : ordinaryPi (FullData.A.row (147664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1074761) := ⟨Elkies28.K28Z036.datum435.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147664 : Fin 149155) 1074761
    Elkies28.K28Z036.datum435.translatedRoot Elkies28.K28Z036.datum436.translatedRoot Elkies28.K28Z036.datum437.translatedRoot
    Elkies28.K28Z036.datum435.exponent Elkies28.K28Z036.datum436.exponent Elkies28.K28Z036.datum437.exponent
    Elkies28.K28Z036.datum435.root Elkies28.K28Z036.datum436.root Elkies28.K28Z036.datum437.root
    83852 83853 83854
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum435 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum435 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum435 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum436 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum436 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum436 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum437 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum437 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum437 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83854, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147664) =
      [(83852, 2), (83853, 2), (83854, 2)])

/-- Fully split scalar CSR row 147665, above 1074839. -/
theorem row_147665 : ordinaryPi (FullData.A.row (147665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1074839) := ⟨Elkies28.K28Z036.datum440.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147665 : Fin 149155) 1074839
    Elkies28.K28Z036.datum440.translatedRoot Elkies28.K28Z036.datum441.translatedRoot Elkies28.K28Z036.datum442.translatedRoot
    Elkies28.K28Z036.datum440.exponent Elkies28.K28Z036.datum441.exponent Elkies28.K28Z036.datum442.exponent
    Elkies28.K28Z036.datum440.root Elkies28.K28Z036.datum441.root Elkies28.K28Z036.datum442.root
    83857 83858 83859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum440 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum440 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum440 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum441 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum441 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum441 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum442 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum442 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum442 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147665) =
      [(83857, 2), (83858, 2), (83859, 2)])

/-- Fully split scalar CSR row 147666, above 1074877. -/
theorem row_147666 : ordinaryPi (FullData.A.row (147666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1074877) := ⟨Elkies28.K28Z036.datum445.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147666 : Fin 149155) 1074877
    Elkies28.K28Z036.datum445.translatedRoot Elkies28.K28Z036.datum446.translatedRoot Elkies28.K28Z036.datum447.translatedRoot
    Elkies28.K28Z036.datum445.exponent Elkies28.K28Z036.datum446.exponent Elkies28.K28Z036.datum447.exponent
    Elkies28.K28Z036.datum445.root Elkies28.K28Z036.datum446.root Elkies28.K28Z036.datum447.root
    83862 83863 83864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum445 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum445 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum445 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum446 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum446 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum446 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum447 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum447 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum447 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147666) =
      [(83862, 2), (83863, 2), (83864, 2)])

/-- Fully split scalar CSR row 147667, above 1074907. -/
theorem row_147667 : ordinaryPi (FullData.A.row (147667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1074907) := ⟨Elkies28.K28Z036.datum451.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147667 : Fin 149155) 1074907
    Elkies28.K28Z036.datum451.translatedRoot Elkies28.K28Z036.datum452.translatedRoot Elkies28.K28Z036.datum453.translatedRoot
    Elkies28.K28Z036.datum451.exponent Elkies28.K28Z036.datum452.exponent Elkies28.K28Z036.datum453.exponent
    Elkies28.K28Z036.datum451.root Elkies28.K28Z036.datum452.root Elkies28.K28Z036.datum453.root
    83868 83869 83870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum451 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum451 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum451 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum452 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum452 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum452 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum453 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum453 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum453 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147667) =
      [(83868, 2), (83869, 2), (83870, 2)])

/-- Fully split scalar CSR row 147668, above 1074917. -/
theorem row_147668 : ordinaryPi (FullData.A.row (147668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1074917) := ⟨Elkies28.K28Z036.datum454.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147668 : Fin 149155) 1074917
    Elkies28.K28Z036.datum454.translatedRoot Elkies28.K28Z036.datum455.translatedRoot Elkies28.K28Z036.datum456.translatedRoot
    Elkies28.K28Z036.datum454.exponent Elkies28.K28Z036.datum455.exponent Elkies28.K28Z036.datum456.exponent
    Elkies28.K28Z036.datum454.root Elkies28.K28Z036.datum455.root Elkies28.K28Z036.datum456.root
    83871 83872 83873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum454 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum454 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum454 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum455 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum455 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum455 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum456 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum456 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum456 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147668) =
      [(83871, 2), (83872, 2), (83873, 2)])

/-- Fully split scalar CSR row 147669, above 1074989. -/
theorem row_147669 : ordinaryPi (FullData.A.row (147669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1074989) := ⟨Elkies28.K28Z036.datum464.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147669 : Fin 149155) 1074989
    Elkies28.K28Z036.datum464.translatedRoot Elkies28.K28Z036.datum465.translatedRoot Elkies28.K28Z036.datum466.translatedRoot
    Elkies28.K28Z036.datum464.exponent Elkies28.K28Z036.datum465.exponent Elkies28.K28Z036.datum466.exponent
    Elkies28.K28Z036.datum464.root Elkies28.K28Z036.datum465.root Elkies28.K28Z036.datum466.root
    83881 83882 83883
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum464 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum464 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum464 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum465 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum465 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum465 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum466 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum466 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum466 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum466 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum466 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83883, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147669) =
      [(83881, 2), (83882, 2), (83883, 2)])

/-- Fully split scalar CSR row 147670, above 1075013. -/
theorem row_147670 : ordinaryPi (FullData.A.row (147670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1075013) := ⟨Elkies28.K28Z036.datum468.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147670 : Fin 149155) 1075013
    Elkies28.K28Z036.datum468.translatedRoot Elkies28.K28Z036.datum469.translatedRoot Elkies28.K28Z036.datum470.translatedRoot
    Elkies28.K28Z036.datum468.exponent Elkies28.K28Z036.datum469.exponent Elkies28.K28Z036.datum470.exponent
    Elkies28.K28Z036.datum468.root Elkies28.K28Z036.datum469.root Elkies28.K28Z036.datum470.root
    83885 83886 83887
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum468 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum468 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum468 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum469 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum469 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum469 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum470 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum470 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum470 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83887, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147670) =
      [(83885, 2), (83886, 2), (83887, 2)])

/-- Fully split scalar CSR row 147671, above 1075027. -/
theorem row_147671 : ordinaryPi (FullData.A.row (147671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1075027) := ⟨Elkies28.K28Z036.datum472.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147671 : Fin 149155) 1075027
    Elkies28.K28Z036.datum472.translatedRoot Elkies28.K28Z036.datum473.translatedRoot Elkies28.K28Z036.datum474.translatedRoot
    Elkies28.K28Z036.datum472.exponent Elkies28.K28Z036.datum473.exponent Elkies28.K28Z036.datum474.exponent
    Elkies28.K28Z036.datum472.root Elkies28.K28Z036.datum473.root Elkies28.K28Z036.datum474.root
    83889 83890 83891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum472 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum472 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum472 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum473 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum473 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum473 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum474 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum474 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum474 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147671) =
      [(83889, 2), (83890, 2), (83891, 2)])

/-- Fully split scalar CSR row 147672, above 1075201. -/
theorem row_147672 : ordinaryPi (FullData.A.row (147672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1075201) := ⟨Elkies28.K28Z036.datum483.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147672 : Fin 149155) 1075201
    Elkies28.K28Z036.datum483.translatedRoot Elkies28.K28Z036.datum484.translatedRoot Elkies28.K28Z036.datum485.translatedRoot
    Elkies28.K28Z036.datum483.exponent Elkies28.K28Z036.datum484.exponent Elkies28.K28Z036.datum485.exponent
    Elkies28.K28Z036.datum483.root Elkies28.K28Z036.datum484.root Elkies28.K28Z036.datum485.root
    83900 83901 83902
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum483 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum483 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum483 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum484 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum484 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum484 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum485 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum485 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum485 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83902, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147672) =
      [(83900, 2), (83901, 2), (83902, 2)])

/-- Fully split scalar CSR row 147673, above 1075279. -/
theorem row_147673 : ordinaryPi (FullData.A.row (147673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1075279) := ⟨Elkies28.K28Z036.datum488.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147673 : Fin 149155) 1075279
    Elkies28.K28Z036.datum488.translatedRoot Elkies28.K28Z036.datum489.translatedRoot Elkies28.K28Z036.datum490.translatedRoot
    Elkies28.K28Z036.datum488.exponent Elkies28.K28Z036.datum489.exponent Elkies28.K28Z036.datum490.exponent
    Elkies28.K28Z036.datum488.root Elkies28.K28Z036.datum489.root Elkies28.K28Z036.datum490.root
    83905 83906 83907
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum488 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum488 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum488 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum489 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum489 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum489 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum490 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum490 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum490 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83907, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147673) =
      [(83905, 2), (83906, 2), (83907, 2)])

/-- Fully split scalar CSR row 147674, above 1075289. -/
theorem row_147674 : ordinaryPi (FullData.A.row (147674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1075289) := ⟨Elkies28.K28Z036.datum491.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147674 : Fin 149155) 1075289
    Elkies28.K28Z036.datum491.translatedRoot Elkies28.K28Z036.datum492.translatedRoot Elkies28.K28Z036.datum493.translatedRoot
    Elkies28.K28Z036.datum491.exponent Elkies28.K28Z036.datum492.exponent Elkies28.K28Z036.datum493.exponent
    Elkies28.K28Z036.datum491.root Elkies28.K28Z036.datum492.root Elkies28.K28Z036.datum493.root
    83908 83909 83910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum491 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum491 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum491 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum492 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum492 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum492 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum493 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum493 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum493 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147674) =
      [(83908, 2), (83909, 2), (83910, 2)])

/-- Fully split scalar CSR row 147675, above 1075303. -/
theorem row_147675 : ordinaryPi (FullData.A.row (147675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1075303) := ⟨Elkies28.K28Z036.datum494.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147675 : Fin 149155) 1075303
    Elkies28.K28Z036.datum494.translatedRoot Elkies28.K28Z036.datum495.translatedRoot Elkies28.K28Z036.datum496.translatedRoot
    Elkies28.K28Z036.datum494.exponent Elkies28.K28Z036.datum495.exponent Elkies28.K28Z036.datum496.exponent
    Elkies28.K28Z036.datum494.root Elkies28.K28Z036.datum495.root Elkies28.K28Z036.datum496.root
    83911 83912 83913
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum494 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum494 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum494 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum495 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum495 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum495 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum496 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum496 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum496 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83913, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147675) =
      [(83911, 2), (83912, 2), (83913, 2)])

/-- Fully split scalar CSR row 147676, above 1075337. -/
theorem row_147676 : ordinaryPi (FullData.A.row (147676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1075337) := ⟨Elkies28.K28Z036.datum497.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147676 : Fin 149155) 1075337
    Elkies28.K28Z036.datum497.translatedRoot Elkies28.K28Z036.datum498.translatedRoot Elkies28.K28Z036.datum499.translatedRoot
    Elkies28.K28Z036.datum497.exponent Elkies28.K28Z036.datum498.exponent Elkies28.K28Z036.datum499.exponent
    Elkies28.K28Z036.datum497.root Elkies28.K28Z036.datum498.root Elkies28.K28Z036.datum499.root
    83914 83915 83916
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum497 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum497 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum497 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum498 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum498 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum498 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum499 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum499 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum499 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83916, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147676) =
      [(83914, 2), (83915, 2), (83916, 2)])

/-- Fully split scalar CSR row 147677, above 1075441. -/
theorem row_147677 : ordinaryPi (FullData.A.row (147677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1075441) := ⟨Elkies28.K28Z036.datum505.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147677 : Fin 149155) 1075441
    Elkies28.K28Z036.datum505.translatedRoot Elkies28.K28Z036.datum506.translatedRoot Elkies28.K28Z036.datum507.translatedRoot
    Elkies28.K28Z036.datum505.exponent Elkies28.K28Z036.datum506.exponent Elkies28.K28Z036.datum507.exponent
    Elkies28.K28Z036.datum505.root Elkies28.K28Z036.datum506.root Elkies28.K28Z036.datum507.root
    83922 83923 83924
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum505 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum505 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum505 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum506 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum506 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum506 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum507 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum507 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum507 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83924, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147677) =
      [(83922, 2), (83923, 2), (83924, 2)])

/-- Fully split scalar CSR row 147678, above 1075651. -/
theorem row_147678 : ordinaryPi (FullData.A.row (147678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1075651) := ⟨Elkies28.K28Z036.datum522.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147678 : Fin 149155) 1075651
    Elkies28.K28Z036.datum522.translatedRoot Elkies28.K28Z036.datum523.translatedRoot Elkies28.K28Z036.datum524.translatedRoot
    Elkies28.K28Z036.datum522.exponent Elkies28.K28Z036.datum523.exponent Elkies28.K28Z036.datum524.exponent
    Elkies28.K28Z036.datum522.root Elkies28.K28Z036.datum523.root Elkies28.K28Z036.datum524.root
    83939 83940 83941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum522 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum522 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum522 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum523 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum523 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum523 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum524 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum524 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum524 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147678) =
      [(83939, 2), (83940, 2), (83941, 2)])

/-- Fully split scalar CSR row 147679, above 1075667. -/
theorem row_147679 : ordinaryPi (FullData.A.row (147679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1075667) := ⟨Elkies28.K28Z036.datum526.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147679 : Fin 149155) 1075667
    Elkies28.K28Z036.datum526.translatedRoot Elkies28.K28Z036.datum527.translatedRoot Elkies28.K28Z036.datum528.translatedRoot
    Elkies28.K28Z036.datum526.exponent Elkies28.K28Z036.datum527.exponent Elkies28.K28Z036.datum528.exponent
    Elkies28.K28Z036.datum526.root Elkies28.K28Z036.datum527.root Elkies28.K28Z036.datum528.root
    83943 83944 83945
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum526 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum526 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum526 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum527 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum527 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum527 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum528 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum528 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum528 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83945, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147679) =
      [(83943, 2), (83944, 2), (83945, 2)])

/-- Fully split scalar CSR row 147680, above 1075703. -/
theorem row_147680 : ordinaryPi (FullData.A.row (147680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1075703) := ⟨Elkies28.K28Z036.datum530.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147680 : Fin 149155) 1075703
    Elkies28.K28Z036.datum530.translatedRoot Elkies28.K28Z036.datum531.translatedRoot Elkies28.K28Z036.datum532.translatedRoot
    Elkies28.K28Z036.datum530.exponent Elkies28.K28Z036.datum531.exponent Elkies28.K28Z036.datum532.exponent
    Elkies28.K28Z036.datum530.root Elkies28.K28Z036.datum531.root Elkies28.K28Z036.datum532.root
    83947 83948 83949
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum530 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum530 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum530 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum531 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum531 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum531 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum532 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum532 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum532 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83949, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147680) =
      [(83947, 2), (83948, 2), (83949, 2)])

/-- Fully split scalar CSR row 147681, above 1075769. -/
theorem row_147681 : ordinaryPi (FullData.A.row (147681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1075769) := ⟨Elkies28.K28Z036.datum535.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147681 : Fin 149155) 1075769
    Elkies28.K28Z036.datum535.translatedRoot Elkies28.K28Z036.datum536.translatedRoot Elkies28.K28Z036.datum537.translatedRoot
    Elkies28.K28Z036.datum535.exponent Elkies28.K28Z036.datum536.exponent Elkies28.K28Z036.datum537.exponent
    Elkies28.K28Z036.datum535.root Elkies28.K28Z036.datum536.root Elkies28.K28Z036.datum537.root
    83952 83953 83954
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum535 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum535 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum535 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum536 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum536 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum536 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum537 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum537 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum537 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83954, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147681) =
      [(83952, 2), (83953, 2), (83954, 2)])

/-- Fully split scalar CSR row 147682, above 1076039. -/
theorem row_147682 : ordinaryPi (FullData.A.row (147682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1076039) := ⟨Elkies28.K28Z036.datum547.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147682 : Fin 149155) 1076039
    Elkies28.K28Z036.datum547.translatedRoot Elkies28.K28Z036.datum548.translatedRoot Elkies28.K28Z036.datum549.translatedRoot
    Elkies28.K28Z036.datum547.exponent Elkies28.K28Z036.datum548.exponent Elkies28.K28Z036.datum549.exponent
    Elkies28.K28Z036.datum547.root Elkies28.K28Z036.datum548.root Elkies28.K28Z036.datum549.root
    83964 83965 83966
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum547 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum547 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum547 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum548 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum548 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum548 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum549 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum549 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum549 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83966, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147682) =
      [(83964, 2), (83965, 2), (83966, 2)])

/-- Fully split scalar CSR row 147683, above 1076057. -/
theorem row_147683 : ordinaryPi (FullData.A.row (147683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1076057) := ⟨Elkies28.K28Z036.datum550.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147683 : Fin 149155) 1076057
    Elkies28.K28Z036.datum550.translatedRoot Elkies28.K28Z036.datum551.translatedRoot Elkies28.K28Z036.datum552.translatedRoot
    Elkies28.K28Z036.datum550.exponent Elkies28.K28Z036.datum551.exponent Elkies28.K28Z036.datum552.exponent
    Elkies28.K28Z036.datum550.root Elkies28.K28Z036.datum551.root Elkies28.K28Z036.datum552.root
    83967 83968 83969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum550 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum550 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum550 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum551 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum551 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum551 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum552 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum552 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum552 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147683) =
      [(83967, 2), (83968, 2), (83969, 2)])

/-- Fully split scalar CSR row 147684, above 1076129. -/
theorem row_147684 : ordinaryPi (FullData.A.row (147684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1076129) := ⟨Elkies28.K28Z036.datum555.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147684 : Fin 149155) 1076129
    Elkies28.K28Z036.datum555.translatedRoot Elkies28.K28Z036.datum556.translatedRoot Elkies28.K28Z036.datum557.translatedRoot
    Elkies28.K28Z036.datum555.exponent Elkies28.K28Z036.datum556.exponent Elkies28.K28Z036.datum557.exponent
    Elkies28.K28Z036.datum555.root Elkies28.K28Z036.datum556.root Elkies28.K28Z036.datum557.root
    83972 83973 83974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum555 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum555 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum555 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum556 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum556 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum556 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum557 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum557 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum557 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147684) =
      [(83972, 2), (83973, 2), (83974, 2)])

/-- Fully split scalar CSR row 147685, above 1076381. -/
theorem row_147685 : ordinaryPi (FullData.A.row (147685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1076381) := ⟨Elkies28.K28Z036.datum568.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147685 : Fin 149155) 1076381
    Elkies28.K28Z036.datum568.translatedRoot Elkies28.K28Z036.datum569.translatedRoot Elkies28.K28Z036.datum570.translatedRoot
    Elkies28.K28Z036.datum568.exponent Elkies28.K28Z036.datum569.exponent Elkies28.K28Z036.datum570.exponent
    Elkies28.K28Z036.datum568.root Elkies28.K28Z036.datum569.root Elkies28.K28Z036.datum570.root
    83985 83986 83987
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum568 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum568 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum568 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum569 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum569 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum569 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum570 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum570 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum570 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83987, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147685) =
      [(83985, 2), (83986, 2), (83987, 2)])

/-- Fully split scalar CSR row 147686, above 1076399. -/
theorem row_147686 : ordinaryPi (FullData.A.row (147686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1076399) := ⟨Elkies28.K28Z036.datum571.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147686 : Fin 149155) 1076399
    Elkies28.K28Z036.datum571.translatedRoot Elkies28.K28Z036.datum572.translatedRoot Elkies28.K28Z036.datum573.translatedRoot
    Elkies28.K28Z036.datum571.exponent Elkies28.K28Z036.datum572.exponent Elkies28.K28Z036.datum573.exponent
    Elkies28.K28Z036.datum571.root Elkies28.K28Z036.datum572.root Elkies28.K28Z036.datum573.root
    83988 83989 83990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum571 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum571 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum571 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum572 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum572 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum572 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum573 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum573 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum573 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147686) =
      [(83988, 2), (83989, 2), (83990, 2)])

/-- Fully split scalar CSR row 147687, above 1076429. -/
theorem row_147687 : ordinaryPi (FullData.A.row (147687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1076429) := ⟨Elkies28.K28Z036.datum575.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147687 : Fin 149155) 1076429
    Elkies28.K28Z036.datum575.translatedRoot Elkies28.K28Z036.datum576.translatedRoot Elkies28.K28Z036.datum577.translatedRoot
    Elkies28.K28Z036.datum575.exponent Elkies28.K28Z036.datum576.exponent Elkies28.K28Z036.datum577.exponent
    Elkies28.K28Z036.datum575.root Elkies28.K28Z036.datum576.root Elkies28.K28Z036.datum577.root
    83992 83993 83994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum575 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum575 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum575 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum576 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum576 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum576 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum577 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum577 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum577 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147687) =
      [(83992, 2), (83993, 2), (83994, 2)])

/-- Fully split scalar CSR row 147688, above 1076501. -/
theorem row_147688 : ordinaryPi (FullData.A.row (147688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1076501) := ⟨Elkies28.K28Z036.datum581.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147688 : Fin 149155) 1076501
    Elkies28.K28Z036.datum581.translatedRoot Elkies28.K28Z036.datum582.translatedRoot Elkies28.K28Z036.datum583.translatedRoot
    Elkies28.K28Z036.datum581.exponent Elkies28.K28Z036.datum582.exponent Elkies28.K28Z036.datum583.exponent
    Elkies28.K28Z036.datum581.root Elkies28.K28Z036.datum582.root Elkies28.K28Z036.datum583.root
    83998 83999 84000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum581 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum581 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum581 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum582 ∈ Elkies28.K28C419.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum582 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum582 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum583 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum583 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum583 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147688) =
      [(83998, 2), (83999, 2), (84000, 2)])

/-- Fully split scalar CSR row 147689, above 1076587. -/
theorem row_147689 : ordinaryPi (FullData.A.row (147689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1076587) := ⟨Elkies28.K28Z036.datum588.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147689 : Fin 149155) 1076587
    Elkies28.K28Z036.datum588.translatedRoot Elkies28.K28Z036.datum589.translatedRoot Elkies28.K28Z036.datum590.translatedRoot
    Elkies28.K28Z036.datum588.exponent Elkies28.K28Z036.datum589.exponent Elkies28.K28Z036.datum590.exponent
    Elkies28.K28Z036.datum588.root Elkies28.K28Z036.datum589.root Elkies28.K28Z036.datum590.root
    84005 84006 84007
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum588 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum588 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum588 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum589 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum589 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum589 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum590 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum590 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum590 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84007, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147689) =
      [(84005, 2), (84006, 2), (84007, 2)])

/-- Fully split scalar CSR row 147690, above 1076611. -/
theorem row_147690 : ordinaryPi (FullData.A.row (147690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1076611) := ⟨Elkies28.K28Z036.datum591.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147690 : Fin 149155) 1076611
    Elkies28.K28Z036.datum591.translatedRoot Elkies28.K28Z036.datum592.translatedRoot Elkies28.K28Z036.datum593.translatedRoot
    Elkies28.K28Z036.datum591.exponent Elkies28.K28Z036.datum592.exponent Elkies28.K28Z036.datum593.exponent
    Elkies28.K28Z036.datum591.root Elkies28.K28Z036.datum592.root Elkies28.K28Z036.datum593.root
    84008 84009 84010
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum591 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum591 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum591 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum592 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum592 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum592 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum593 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum593 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum593 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84010, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147690) =
      [(84008, 2), (84009, 2), (84010, 2)])

/-- Fully split scalar CSR row 147691, above 1076639. -/
theorem row_147691 : ordinaryPi (FullData.A.row (147691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1076639) := ⟨Elkies28.K28Z036.datum594.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147691 : Fin 149155) 1076639
    Elkies28.K28Z036.datum594.translatedRoot Elkies28.K28Z036.datum595.translatedRoot Elkies28.K28Z036.datum596.translatedRoot
    Elkies28.K28Z036.datum594.exponent Elkies28.K28Z036.datum595.exponent Elkies28.K28Z036.datum596.exponent
    Elkies28.K28Z036.datum594.root Elkies28.K28Z036.datum595.root Elkies28.K28Z036.datum596.root
    84011 84012 84013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum594 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum594 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum594 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum595 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum595 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum595 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum596 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum596 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum596 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147691) =
      [(84011, 2), (84012, 2), (84013, 2)])

/-- Fully split scalar CSR row 147692, above 1076821. -/
theorem row_147692 : ordinaryPi (FullData.A.row (147692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1076821) := ⟨Elkies28.K28Z036.datum604.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147692 : Fin 149155) 1076821
    Elkies28.K28Z036.datum604.translatedRoot Elkies28.K28Z036.datum605.translatedRoot Elkies28.K28Z036.datum606.translatedRoot
    Elkies28.K28Z036.datum604.exponent Elkies28.K28Z036.datum605.exponent Elkies28.K28Z036.datum606.exponent
    Elkies28.K28Z036.datum604.root Elkies28.K28Z036.datum605.root Elkies28.K28Z036.datum606.root
    84021 84022 84023
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum604 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum604 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum604 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum605 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum605 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum605 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum606 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum606 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum606 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84023, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147692) =
      [(84021, 2), (84022, 2), (84023, 2)])

/-- Fully split scalar CSR row 147693, above 1076879. -/
theorem row_147693 : ordinaryPi (FullData.A.row (147693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1076879) := ⟨Elkies28.K28Z036.datum610.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147693 : Fin 149155) 1076879
    Elkies28.K28Z036.datum610.translatedRoot Elkies28.K28Z036.datum611.translatedRoot Elkies28.K28Z036.datum612.translatedRoot
    Elkies28.K28Z036.datum610.exponent Elkies28.K28Z036.datum611.exponent Elkies28.K28Z036.datum612.exponent
    Elkies28.K28Z036.datum610.root Elkies28.K28Z036.datum611.root Elkies28.K28Z036.datum612.root
    84027 84028 84029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum610 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum610 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum610 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum611 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum611 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum611 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum612 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum612 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum612 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147693) =
      [(84027, 2), (84028, 2), (84029, 2)])

/-- Fully split scalar CSR row 147694, above 1077079. -/
theorem row_147694 : ordinaryPi (FullData.A.row (147694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1077079) := ⟨Elkies28.K28Z036.datum618.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147694 : Fin 149155) 1077079
    Elkies28.K28Z036.datum618.translatedRoot Elkies28.K28Z036.datum619.translatedRoot Elkies28.K28Z036.datum620.translatedRoot
    Elkies28.K28Z036.datum618.exponent Elkies28.K28Z036.datum619.exponent Elkies28.K28Z036.datum620.exponent
    Elkies28.K28Z036.datum618.root Elkies28.K28Z036.datum619.root Elkies28.K28Z036.datum620.root
    84035 84036 84037
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum618 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum618 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum618 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum619 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum619 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum619 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum620 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum620 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum620 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84037, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147694) =
      [(84035, 2), (84036, 2), (84037, 2)])

/-- Fully split scalar CSR row 147695, above 1077533. -/
theorem row_147695 : ordinaryPi (FullData.A.row (147695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1077533) := ⟨Elkies28.K28Z036.datum632.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147695 : Fin 149155) 1077533
    Elkies28.K28Z036.datum632.translatedRoot Elkies28.K28Z036.datum633.translatedRoot Elkies28.K28Z036.datum634.translatedRoot
    Elkies28.K28Z036.datum632.exponent Elkies28.K28Z036.datum633.exponent Elkies28.K28Z036.datum634.exponent
    Elkies28.K28Z036.datum632.root Elkies28.K28Z036.datum633.root Elkies28.K28Z036.datum634.root
    84049 84050 84051
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum632 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum632 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum632 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum633 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum633 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum633 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum634 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum634 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum634 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84051, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147695) =
      [(84049, 2), (84050, 2), (84051, 2)])

/-- Fully split scalar CSR row 147696, above 1077541. -/
theorem row_147696 : ordinaryPi (FullData.A.row (147696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1077541) := ⟨Elkies28.K28Z036.datum635.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147696 : Fin 149155) 1077541
    Elkies28.K28Z036.datum635.translatedRoot Elkies28.K28Z036.datum636.translatedRoot Elkies28.K28Z036.datum637.translatedRoot
    Elkies28.K28Z036.datum635.exponent Elkies28.K28Z036.datum636.exponent Elkies28.K28Z036.datum637.exponent
    Elkies28.K28Z036.datum635.root Elkies28.K28Z036.datum636.root Elkies28.K28Z036.datum637.root
    84052 84053 84054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum635 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum635 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum635 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum636 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum636 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum636 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum637 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum637 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum637 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147696) =
      [(84052, 2), (84053, 2), (84054, 2)])

/-- Fully split scalar CSR row 147697, above 1077563. -/
theorem row_147697 : ordinaryPi (FullData.A.row (147697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1077563) := ⟨Elkies28.K28Z036.datum638.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147697 : Fin 149155) 1077563
    Elkies28.K28Z036.datum638.translatedRoot Elkies28.K28Z036.datum639.translatedRoot Elkies28.K28Z036.datum640.translatedRoot
    Elkies28.K28Z036.datum638.exponent Elkies28.K28Z036.datum639.exponent Elkies28.K28Z036.datum640.exponent
    Elkies28.K28Z036.datum638.root Elkies28.K28Z036.datum639.root Elkies28.K28Z036.datum640.root
    84055 84056 84057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum638 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum638 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum638 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum639 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum639 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum639 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum640 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum640 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum640 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147697) =
      [(84055, 2), (84056, 2), (84057, 2)])

/-- Fully split scalar CSR row 147698, above 1077641. -/
theorem row_147698 : ordinaryPi (FullData.A.row (147698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1077641) := ⟨Elkies28.K28Z036.datum641.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147698 : Fin 149155) 1077641
    Elkies28.K28Z036.datum641.translatedRoot Elkies28.K28Z036.datum642.translatedRoot Elkies28.K28Z036.datum643.translatedRoot
    Elkies28.K28Z036.datum641.exponent Elkies28.K28Z036.datum642.exponent Elkies28.K28Z036.datum643.exponent
    Elkies28.K28Z036.datum641.root Elkies28.K28Z036.datum642.root Elkies28.K28Z036.datum643.root
    84058 84059 84060
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum641 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum641 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum641 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum642 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum642 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum642 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum643 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum643 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum643 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84060, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147698) =
      [(84058, 2), (84059, 2), (84060, 2)])

/-- Fully split scalar CSR row 147699, above 1077743. -/
theorem row_147699 : ordinaryPi (FullData.A.row (147699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1077743) := ⟨Elkies28.K28Z036.datum650.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147699 : Fin 149155) 1077743
    Elkies28.K28Z036.datum650.translatedRoot Elkies28.K28Z036.datum651.translatedRoot Elkies28.K28Z036.datum652.translatedRoot
    Elkies28.K28Z036.datum650.exponent Elkies28.K28Z036.datum651.exponent Elkies28.K28Z036.datum652.exponent
    Elkies28.K28Z036.datum650.root Elkies28.K28Z036.datum651.root Elkies28.K28Z036.datum652.root
    84067 84068 84069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum650 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum650 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum650 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum651 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum651 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum651 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum652 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum652 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum652 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147699) =
      [(84067, 2), (84068, 2), (84069, 2)])

/-- Fully split scalar CSR row 147700, above 1077751. -/
theorem row_147700 : ordinaryPi (FullData.A.row (147700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1077751) := ⟨Elkies28.K28Z036.datum653.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147700 : Fin 149155) 1077751
    Elkies28.K28Z036.datum653.translatedRoot Elkies28.K28Z036.datum654.translatedRoot Elkies28.K28Z036.datum655.translatedRoot
    Elkies28.K28Z036.datum653.exponent Elkies28.K28Z036.datum654.exponent Elkies28.K28Z036.datum655.exponent
    Elkies28.K28Z036.datum653.root Elkies28.K28Z036.datum654.root Elkies28.K28Z036.datum655.root
    84070 84071 84072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum653 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum653 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum653 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum654 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum654 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum654 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum655 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum655 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum655 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147700) =
      [(84070, 2), (84071, 2), (84072, 2)])

/-- Fully split scalar CSR row 147701, above 1077793. -/
theorem row_147701 : ordinaryPi (FullData.A.row (147701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1077793) := ⟨Elkies28.K28Z036.datum658.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147701 : Fin 149155) 1077793
    Elkies28.K28Z036.datum658.translatedRoot Elkies28.K28Z036.datum659.translatedRoot Elkies28.K28Z036.datum660.translatedRoot
    Elkies28.K28Z036.datum658.exponent Elkies28.K28Z036.datum659.exponent Elkies28.K28Z036.datum660.exponent
    Elkies28.K28Z036.datum658.root Elkies28.K28Z036.datum659.root Elkies28.K28Z036.datum660.root
    84075 84076 84077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum658 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum658 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum658 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum659 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum659 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum659 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum660 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum660 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum660 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147701) =
      [(84075, 2), (84076, 2), (84077, 2)])

/-- Fully split scalar CSR row 147702, above 1077997. -/
theorem row_147702 : ordinaryPi (FullData.A.row (147702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1077997) := ⟨Elkies28.K28Z036.datum668.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147702 : Fin 149155) 1077997
    Elkies28.K28Z036.datum668.translatedRoot Elkies28.K28Z036.datum669.translatedRoot Elkies28.K28Z036.datum670.translatedRoot
    Elkies28.K28Z036.datum668.exponent Elkies28.K28Z036.datum669.exponent Elkies28.K28Z036.datum670.exponent
    Elkies28.K28Z036.datum668.root Elkies28.K28Z036.datum669.root Elkies28.K28Z036.datum670.root
    84085 84086 84087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum668 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum668 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum668 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum669 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum669 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum669 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum670 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum670 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum670 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147702) =
      [(84085, 2), (84086, 2), (84087, 2)])

/-- Fully split scalar CSR row 147703, above 1078043. -/
theorem row_147703 : ordinaryPi (FullData.A.row (147703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1078043) := ⟨Elkies28.K28Z036.datum674.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147703 : Fin 149155) 1078043
    Elkies28.K28Z036.datum674.translatedRoot Elkies28.K28Z036.datum675.translatedRoot Elkies28.K28Z036.datum676.translatedRoot
    Elkies28.K28Z036.datum674.exponent Elkies28.K28Z036.datum675.exponent Elkies28.K28Z036.datum676.exponent
    Elkies28.K28Z036.datum674.root Elkies28.K28Z036.datum675.root Elkies28.K28Z036.datum676.root
    84091 84092 84093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum674 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum674 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum674 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum675 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum675 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum675 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum676 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum676 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum676 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147703) =
      [(84091, 2), (84092, 2), (84093, 2)])

/-- Fully split scalar CSR row 147704, above 1078127. -/
theorem row_147704 : ordinaryPi (FullData.A.row (147704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1078127) := ⟨Elkies28.K28Z036.datum679.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147704 : Fin 149155) 1078127
    Elkies28.K28Z036.datum679.translatedRoot Elkies28.K28Z036.datum680.translatedRoot Elkies28.K28Z036.datum681.translatedRoot
    Elkies28.K28Z036.datum679.exponent Elkies28.K28Z036.datum680.exponent Elkies28.K28Z036.datum681.exponent
    Elkies28.K28Z036.datum679.root Elkies28.K28Z036.datum680.root Elkies28.K28Z036.datum681.root
    84096 84097 84098
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum679 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum679 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum679 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum680 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum680 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum680 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum681 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum681 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum681 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84098, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147704) =
      [(84096, 2), (84097, 2), (84098, 2)])

/-- Fully split scalar CSR row 147705, above 1078159. -/
theorem row_147705 : ordinaryPi (FullData.A.row (147705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1078159) := ⟨Elkies28.K28Z036.datum684.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147705 : Fin 149155) 1078159
    Elkies28.K28Z036.datum684.translatedRoot Elkies28.K28Z036.datum685.translatedRoot Elkies28.K28Z036.datum686.translatedRoot
    Elkies28.K28Z036.datum684.exponent Elkies28.K28Z036.datum685.exponent Elkies28.K28Z036.datum686.exponent
    Elkies28.K28Z036.datum684.root Elkies28.K28Z036.datum685.root Elkies28.K28Z036.datum686.root
    84101 84102 84103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum684 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum684 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum684 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum685 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum685 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum685 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum686 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum686 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum686 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147705) =
      [(84101, 2), (84102, 2), (84103, 2)])

/-- Fully split scalar CSR row 147706, above 1078247. -/
theorem row_147706 : ordinaryPi (FullData.A.row (147706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1078247) := ⟨Elkies28.K28Z036.datum690.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147706 : Fin 149155) 1078247
    Elkies28.K28Z036.datum690.translatedRoot Elkies28.K28Z036.datum691.translatedRoot Elkies28.K28Z036.datum692.translatedRoot
    Elkies28.K28Z036.datum690.exponent Elkies28.K28Z036.datum691.exponent Elkies28.K28Z036.datum692.exponent
    Elkies28.K28Z036.datum690.root Elkies28.K28Z036.datum691.root Elkies28.K28Z036.datum692.root
    84107 84108 84109
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum690 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum690 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum690 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum691 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum691 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum691 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum692 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum692 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum692 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84109, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147706) =
      [(84107, 2), (84108, 2), (84109, 2)])

/-- Fully split scalar CSR row 147707, above 1078417. -/
theorem row_147707 : ordinaryPi (FullData.A.row (147707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1078417) := ⟨Elkies28.K28Z036.datum699.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147707 : Fin 149155) 1078417
    Elkies28.K28Z036.datum699.translatedRoot Elkies28.K28Z036.datum700.translatedRoot Elkies28.K28Z036.datum701.translatedRoot
    Elkies28.K28Z036.datum699.exponent Elkies28.K28Z036.datum700.exponent Elkies28.K28Z036.datum701.exponent
    Elkies28.K28Z036.datum699.root Elkies28.K28Z036.datum700.root Elkies28.K28Z036.datum701.root
    84116 84117 84118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum699 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum699 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum699 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum700 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum700 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum700 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum701 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum701 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum701 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147707) =
      [(84116, 2), (84117, 2), (84118, 2)])

/-- Fully split scalar CSR row 147708, above 1078471. -/
theorem row_147708 : ordinaryPi (FullData.A.row (147708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1078471) := ⟨Elkies28.K28Z036.datum702.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147708 : Fin 149155) 1078471
    Elkies28.K28Z036.datum702.translatedRoot Elkies28.K28Z036.datum703.translatedRoot Elkies28.K28Z036.datum704.translatedRoot
    Elkies28.K28Z036.datum702.exponent Elkies28.K28Z036.datum703.exponent Elkies28.K28Z036.datum704.exponent
    Elkies28.K28Z036.datum702.root Elkies28.K28Z036.datum703.root Elkies28.K28Z036.datum704.root
    84119 84120 84121
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum702 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum702 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum702 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum703 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum703 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum703 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum704 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum704 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum704 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84121, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147708) =
      [(84119, 2), (84120, 2), (84121, 2)])

/-- Fully split scalar CSR row 147709, above 1078507. -/
theorem row_147709 : ordinaryPi (FullData.A.row (147709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1078507) := ⟨Elkies28.K28Z036.datum706.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147709 : Fin 149155) 1078507
    Elkies28.K28Z036.datum706.translatedRoot Elkies28.K28Z036.datum707.translatedRoot Elkies28.K28Z036.datum708.translatedRoot
    Elkies28.K28Z036.datum706.exponent Elkies28.K28Z036.datum707.exponent Elkies28.K28Z036.datum708.exponent
    Elkies28.K28Z036.datum706.root Elkies28.K28Z036.datum707.root Elkies28.K28Z036.datum708.root
    84123 84124 84125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum706 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum706 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum706 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum707 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum707 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum707 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum708 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum708 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum708 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147709) =
      [(84123, 2), (84124, 2), (84125, 2)])

/-- Fully split scalar CSR row 147710, above 1078681. -/
theorem row_147710 : ordinaryPi (FullData.A.row (147710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1078681) := ⟨Elkies28.K28Z036.datum713.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147710 : Fin 149155) 1078681
    Elkies28.K28Z036.datum713.translatedRoot Elkies28.K28Z036.datum714.translatedRoot Elkies28.K28Z036.datum715.translatedRoot
    Elkies28.K28Z036.datum713.exponent Elkies28.K28Z036.datum714.exponent Elkies28.K28Z036.datum715.exponent
    Elkies28.K28Z036.datum713.root Elkies28.K28Z036.datum714.root Elkies28.K28Z036.datum715.root
    84130 84131 84132
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum713 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum713 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum713 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum714 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum714 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum714 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum715 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum715 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum715 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84132, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147710) =
      [(84130, 2), (84131, 2), (84132, 2)])

/-- Fully split scalar CSR row 147711, above 1078691. -/
theorem row_147711 : ordinaryPi (FullData.A.row (147711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1078691) := ⟨Elkies28.K28Z036.datum716.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147711 : Fin 149155) 1078691
    Elkies28.K28Z036.datum716.translatedRoot Elkies28.K28Z036.datum717.translatedRoot Elkies28.K28Z036.datum718.translatedRoot
    Elkies28.K28Z036.datum716.exponent Elkies28.K28Z036.datum717.exponent Elkies28.K28Z036.datum718.exponent
    Elkies28.K28Z036.datum716.root Elkies28.K28Z036.datum717.root Elkies28.K28Z036.datum718.root
    84133 84134 84135
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum716 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum716 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum716 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum717 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum717 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum717 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum718 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum718 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum718 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84135, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147711) =
      [(84133, 2), (84134, 2), (84135, 2)])

/-- Fully split scalar CSR row 147712, above 1078757. -/
theorem row_147712 : ordinaryPi (FullData.A.row (147712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1078757) := ⟨Elkies28.K28Z036.datum722.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147712 : Fin 149155) 1078757
    Elkies28.K28Z036.datum722.translatedRoot Elkies28.K28Z036.datum723.translatedRoot Elkies28.K28Z036.datum724.translatedRoot
    Elkies28.K28Z036.datum722.exponent Elkies28.K28Z036.datum723.exponent Elkies28.K28Z036.datum724.exponent
    Elkies28.K28Z036.datum722.root Elkies28.K28Z036.datum723.root Elkies28.K28Z036.datum724.root
    84139 84140 84141
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum722 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum722 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum722 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum723 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum723 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum723 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum724 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum724 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum724 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84141, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147712) =
      [(84139, 2), (84140, 2), (84141, 2)])

/-- Fully split scalar CSR row 147713, above 1078813. -/
theorem row_147713 : ordinaryPi (FullData.A.row (147713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1078813) := ⟨Elkies28.K28Z036.datum726.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147713 : Fin 149155) 1078813
    Elkies28.K28Z036.datum726.translatedRoot Elkies28.K28Z036.datum727.translatedRoot Elkies28.K28Z036.datum728.translatedRoot
    Elkies28.K28Z036.datum726.exponent Elkies28.K28Z036.datum727.exponent Elkies28.K28Z036.datum728.exponent
    Elkies28.K28Z036.datum726.root Elkies28.K28Z036.datum727.root Elkies28.K28Z036.datum728.root
    84143 84144 84145
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum726 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum726 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum726 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum727 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum727 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum727 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum728 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum728 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum728 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84145, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147713) =
      [(84143, 2), (84144, 2), (84145, 2)])

/-- Fully split scalar CSR row 147714, above 1078841. -/
theorem row_147714 : ordinaryPi (FullData.A.row (147714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1078841) := ⟨Elkies28.K28Z036.datum729.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147714 : Fin 149155) 1078841
    Elkies28.K28Z036.datum729.translatedRoot Elkies28.K28Z036.datum730.translatedRoot Elkies28.K28Z036.datum731.translatedRoot
    Elkies28.K28Z036.datum729.exponent Elkies28.K28Z036.datum730.exponent Elkies28.K28Z036.datum731.exponent
    Elkies28.K28Z036.datum729.root Elkies28.K28Z036.datum730.root Elkies28.K28Z036.datum731.root
    84146 84147 84148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum729 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum729 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum729 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum730 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum730 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum730 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum731 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum731 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum731 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147714) =
      [(84146, 2), (84147, 2), (84148, 2)])

/-- Fully split scalar CSR row 147715, above 1078879. -/
theorem row_147715 : ordinaryPi (FullData.A.row (147715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1078879) := ⟨Elkies28.K28Z036.datum733.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147715 : Fin 149155) 1078879
    Elkies28.K28Z036.datum733.translatedRoot Elkies28.K28Z036.datum734.translatedRoot Elkies28.K28Z036.datum735.translatedRoot
    Elkies28.K28Z036.datum733.exponent Elkies28.K28Z036.datum734.exponent Elkies28.K28Z036.datum735.exponent
    Elkies28.K28Z036.datum733.root Elkies28.K28Z036.datum734.root Elkies28.K28Z036.datum735.root
    84150 84151 84152
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum733 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum733 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum733 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum734 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum734 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum734 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum735 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum735 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum735 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84152, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147715) =
      [(84150, 2), (84151, 2), (84152, 2)])

/-- Fully split scalar CSR row 147716, above 1079077. -/
theorem row_147716 : ordinaryPi (FullData.A.row (147716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079077) := ⟨Elkies28.K28Z036.datum745.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147716 : Fin 149155) 1079077
    Elkies28.K28Z036.datum745.translatedRoot Elkies28.K28Z036.datum746.translatedRoot Elkies28.K28Z036.datum747.translatedRoot
    Elkies28.K28Z036.datum745.exponent Elkies28.K28Z036.datum746.exponent Elkies28.K28Z036.datum747.exponent
    Elkies28.K28Z036.datum745.root Elkies28.K28Z036.datum746.root Elkies28.K28Z036.datum747.root
    84162 84163 84164
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum745 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum745 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum745 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum746 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum746 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum746 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum747 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum747 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum747 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84164, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147716) =
      [(84162, 2), (84163, 2), (84164, 2)])

/-- Fully split scalar CSR row 147717, above 1079107. -/
theorem row_147717 : ordinaryPi (FullData.A.row (147717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079107) := ⟨Elkies28.K28Z036.datum749.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147717 : Fin 149155) 1079107
    Elkies28.K28Z036.datum749.translatedRoot Elkies28.K28Z036.datum750.translatedRoot Elkies28.K28Z036.datum751.translatedRoot
    Elkies28.K28Z036.datum749.exponent Elkies28.K28Z036.datum750.exponent Elkies28.K28Z036.datum751.exponent
    Elkies28.K28Z036.datum749.root Elkies28.K28Z036.datum750.root Elkies28.K28Z036.datum751.root
    84166 84167 84168
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum749 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum749 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum749 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum750 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum750 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum750 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum751 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum751 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum751 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84168, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147717) =
      [(84166, 2), (84167, 2), (84168, 2)])

/-- Fully split scalar CSR row 147718, above 1079123. -/
theorem row_147718 : ordinaryPi (FullData.A.row (147718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079123) := ⟨Elkies28.K28Z036.datum752.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147718 : Fin 149155) 1079123
    Elkies28.K28Z036.datum752.translatedRoot Elkies28.K28Z036.datum753.translatedRoot Elkies28.K28Z036.datum754.translatedRoot
    Elkies28.K28Z036.datum752.exponent Elkies28.K28Z036.datum753.exponent Elkies28.K28Z036.datum754.exponent
    Elkies28.K28Z036.datum752.root Elkies28.K28Z036.datum753.root Elkies28.K28Z036.datum754.root
    84169 84170 84171
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum752 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum752 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum752 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum753 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum753 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum753 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum754 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum754 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum754 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84171, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147718) =
      [(84169, 2), (84170, 2), (84171, 2)])

/-- Fully split scalar CSR row 147719, above 1079173. -/
theorem row_147719 : ordinaryPi (FullData.A.row (147719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079173) := ⟨Elkies28.K28Z036.datum756.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147719 : Fin 149155) 1079173
    Elkies28.K28Z036.datum756.translatedRoot Elkies28.K28Z036.datum757.translatedRoot Elkies28.K28Z036.datum758.translatedRoot
    Elkies28.K28Z036.datum756.exponent Elkies28.K28Z036.datum757.exponent Elkies28.K28Z036.datum758.exponent
    Elkies28.K28Z036.datum756.root Elkies28.K28Z036.datum757.root Elkies28.K28Z036.datum758.root
    84173 84174 84175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum756 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum756 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum756 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum757 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum757 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum757 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum758 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum758 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum758 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147719) =
      [(84173, 2), (84174, 2), (84175, 2)])

/-- Fully split scalar CSR row 147720, above 1079213. -/
theorem row_147720 : ordinaryPi (FullData.A.row (147720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079213) := ⟨Elkies28.K28Z036.datum760.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147720 : Fin 149155) 1079213
    Elkies28.K28Z036.datum760.translatedRoot Elkies28.K28Z036.datum761.translatedRoot Elkies28.K28Z036.datum762.translatedRoot
    Elkies28.K28Z036.datum760.exponent Elkies28.K28Z036.datum761.exponent Elkies28.K28Z036.datum762.exponent
    Elkies28.K28Z036.datum760.root Elkies28.K28Z036.datum761.root Elkies28.K28Z036.datum762.root
    84177 84178 84179
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum760 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum760 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum760 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum761 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum761 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum761 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum762 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum762 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum762 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84179, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147720) =
      [(84177, 2), (84178, 2), (84179, 2)])

/-- Fully split scalar CSR row 147721, above 1079251. -/
theorem row_147721 : ordinaryPi (FullData.A.row (147721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079251) := ⟨Elkies28.K28Z036.datum765.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147721 : Fin 149155) 1079251
    Elkies28.K28Z036.datum765.translatedRoot Elkies28.K28Z036.datum766.translatedRoot Elkies28.K28Z036.datum767.translatedRoot
    Elkies28.K28Z036.datum765.exponent Elkies28.K28Z036.datum766.exponent Elkies28.K28Z036.datum767.exponent
    Elkies28.K28Z036.datum765.root Elkies28.K28Z036.datum766.root Elkies28.K28Z036.datum767.root
    84182 84183 84184
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum765 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum765 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum765 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum766 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum766 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum766 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum767 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum767 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum767 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84184, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147721) =
      [(84182, 2), (84183, 2), (84184, 2)])

/-- Fully split scalar CSR row 147722, above 1079291. -/
theorem row_147722 : ordinaryPi (FullData.A.row (147722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079291) := ⟨Elkies28.K28Z036.datum768.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147722 : Fin 149155) 1079291
    Elkies28.K28Z036.datum768.translatedRoot Elkies28.K28Z036.datum769.translatedRoot Elkies28.K28Z036.datum770.translatedRoot
    Elkies28.K28Z036.datum768.exponent Elkies28.K28Z036.datum769.exponent Elkies28.K28Z036.datum770.exponent
    Elkies28.K28Z036.datum768.root Elkies28.K28Z036.datum769.root Elkies28.K28Z036.datum770.root
    84185 84186 84187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum768 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum768 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum768 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum769 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum769 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum769 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum770 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum770 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum770 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147722) =
      [(84185, 2), (84186, 2), (84187, 2)])

/-- Fully split scalar CSR row 147723, above 1079359. -/
theorem row_147723 : ordinaryPi (FullData.A.row (147723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079359) := ⟨Elkies28.K28Z036.datum776.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147723 : Fin 149155) 1079359
    Elkies28.K28Z036.datum776.translatedRoot Elkies28.K28Z036.datum777.translatedRoot Elkies28.K28Z036.datum778.translatedRoot
    Elkies28.K28Z036.datum776.exponent Elkies28.K28Z036.datum777.exponent Elkies28.K28Z036.datum778.exponent
    Elkies28.K28Z036.datum776.root Elkies28.K28Z036.datum777.root Elkies28.K28Z036.datum778.root
    84193 84194 84195
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum776 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum776 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum776 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum777 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum777 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum777 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum778 ∈ Elkies28.K28C420.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum778 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum778 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84195, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147723) =
      [(84193, 2), (84194, 2), (84195, 2)])

/-- Fully split scalar CSR row 147724, above 1079539. -/
theorem row_147724 : ordinaryPi (FullData.A.row (147724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079539) := ⟨Elkies28.K28Z036.datum787.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147724 : Fin 149155) 1079539
    Elkies28.K28Z036.datum787.translatedRoot Elkies28.K28Z036.datum788.translatedRoot Elkies28.K28Z036.datum789.translatedRoot
    Elkies28.K28Z036.datum787.exponent Elkies28.K28Z036.datum788.exponent Elkies28.K28Z036.datum789.exponent
    Elkies28.K28Z036.datum787.root Elkies28.K28Z036.datum788.root Elkies28.K28Z036.datum789.root
    84204 84205 84206
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum787 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum787 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum787 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum788 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum788 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum788 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum789 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum789 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum789 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84206, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147724) =
      [(84204, 2), (84205, 2), (84206, 2)])

/-- Fully split scalar CSR row 147725, above 1079621. -/
theorem row_147725 : ordinaryPi (FullData.A.row (147725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079621) := ⟨Elkies28.K28Z036.datum791.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147725 : Fin 149155) 1079621
    Elkies28.K28Z036.datum791.translatedRoot Elkies28.K28Z036.datum792.translatedRoot Elkies28.K28Z036.datum793.translatedRoot
    Elkies28.K28Z036.datum791.exponent Elkies28.K28Z036.datum792.exponent Elkies28.K28Z036.datum793.exponent
    Elkies28.K28Z036.datum791.root Elkies28.K28Z036.datum792.root Elkies28.K28Z036.datum793.root
    84208 84209 84210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum791 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum791 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum791 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum792 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum792 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum792 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum793 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum793 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum793 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147725) =
      [(84208, 2), (84209, 2), (84210, 2)])

/-- Fully split scalar CSR row 147726, above 1079681. -/
theorem row_147726 : ordinaryPi (FullData.A.row (147726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079681) := ⟨Elkies28.K28Z036.datum797.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147726 : Fin 149155) 1079681
    Elkies28.K28Z036.datum797.translatedRoot Elkies28.K28Z036.datum798.translatedRoot Elkies28.K28Z036.datum799.translatedRoot
    Elkies28.K28Z036.datum797.exponent Elkies28.K28Z036.datum798.exponent Elkies28.K28Z036.datum799.exponent
    Elkies28.K28Z036.datum797.root Elkies28.K28Z036.datum798.root Elkies28.K28Z036.datum799.root
    84214 84215 84216
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum797 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum797 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum797 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum798 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum798 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum798 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum799 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum799 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum799 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84216, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147726) =
      [(84214, 2), (84215, 2), (84216, 2)])

/-- Fully split scalar CSR row 147727, above 1079809. -/
theorem row_147727 : ordinaryPi (FullData.A.row (147727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079809) := ⟨Elkies28.K28Z036.datum806.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147727 : Fin 149155) 1079809
    Elkies28.K28Z036.datum806.translatedRoot Elkies28.K28Z036.datum807.translatedRoot Elkies28.K28Z036.datum808.translatedRoot
    Elkies28.K28Z036.datum806.exponent Elkies28.K28Z036.datum807.exponent Elkies28.K28Z036.datum808.exponent
    Elkies28.K28Z036.datum806.root Elkies28.K28Z036.datum807.root Elkies28.K28Z036.datum808.root
    84223 84224 84225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum806 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum806 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum806 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum807 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum807 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum807 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum808 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum808 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum808 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147727) =
      [(84223, 2), (84224, 2), (84225, 2)])

/-- Fully split scalar CSR row 147728, above 1079821. -/
theorem row_147728 : ordinaryPi (FullData.A.row (147728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079821) := ⟨Elkies28.K28Z036.datum809.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147728 : Fin 149155) 1079821
    Elkies28.K28Z036.datum809.translatedRoot Elkies28.K28Z036.datum810.translatedRoot Elkies28.K28Z036.datum811.translatedRoot
    Elkies28.K28Z036.datum809.exponent Elkies28.K28Z036.datum810.exponent Elkies28.K28Z036.datum811.exponent
    Elkies28.K28Z036.datum809.root Elkies28.K28Z036.datum810.root Elkies28.K28Z036.datum811.root
    84226 84227 84228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum809 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum809 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum809 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum810 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum810 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum810 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum811 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum811 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum811 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147728) =
      [(84226, 2), (84227, 2), (84228, 2)])

/-- Fully split scalar CSR row 147729, above 1079861. -/
theorem row_147729 : ordinaryPi (FullData.A.row (147729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079861) := ⟨Elkies28.K28Z036.datum813.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147729 : Fin 149155) 1079861
    Elkies28.K28Z036.datum813.translatedRoot Elkies28.K28Z036.datum814.translatedRoot Elkies28.K28Z036.datum815.translatedRoot
    Elkies28.K28Z036.datum813.exponent Elkies28.K28Z036.datum814.exponent Elkies28.K28Z036.datum815.exponent
    Elkies28.K28Z036.datum813.root Elkies28.K28Z036.datum814.root Elkies28.K28Z036.datum815.root
    84230 84231 84232
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum813 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum813 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum813 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum814 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum814 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum814 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum815 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum815 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum815 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84232, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147729) =
      [(84230, 2), (84231, 2), (84232, 2)])

/-- Fully split scalar CSR row 147730, above 1079879. -/
theorem row_147730 : ordinaryPi (FullData.A.row (147730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079879) := ⟨Elkies28.K28Z036.datum817.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147730 : Fin 149155) 1079879
    Elkies28.K28Z036.datum817.translatedRoot Elkies28.K28Z036.datum818.translatedRoot Elkies28.K28Z036.datum819.translatedRoot
    Elkies28.K28Z036.datum817.exponent Elkies28.K28Z036.datum818.exponent Elkies28.K28Z036.datum819.exponent
    Elkies28.K28Z036.datum817.root Elkies28.K28Z036.datum818.root Elkies28.K28Z036.datum819.root
    84234 84235 84236
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum817 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum817 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum817 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum818 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum818 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum818 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum818 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum818 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum819 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum819 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum819 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84236, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147730) =
      [(84234, 2), (84235, 2), (84236, 2)])

/-- Fully split scalar CSR row 147731, above 1079929. -/
theorem row_147731 : ordinaryPi (FullData.A.row (147731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079929) := ⟨Elkies28.K28Z036.datum822.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147731 : Fin 149155) 1079929
    Elkies28.K28Z036.datum822.translatedRoot Elkies28.K28Z036.datum823.translatedRoot Elkies28.K28Z036.datum824.translatedRoot
    Elkies28.K28Z036.datum822.exponent Elkies28.K28Z036.datum823.exponent Elkies28.K28Z036.datum824.exponent
    Elkies28.K28Z036.datum822.root Elkies28.K28Z036.datum823.root Elkies28.K28Z036.datum824.root
    84239 84240 84241
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum822 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum822 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum822 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum823 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum823 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum823 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum824 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum824 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum824 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84241, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147731) =
      [(84239, 2), (84240, 2), (84241, 2)])

/-- Fully split scalar CSR row 147732, above 1079983. -/
theorem row_147732 : ordinaryPi (FullData.A.row (147732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079983) := ⟨Elkies28.K28Z036.datum827.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147732 : Fin 149155) 1079983
    Elkies28.K28Z036.datum827.translatedRoot Elkies28.K28Z036.datum828.translatedRoot Elkies28.K28Z036.datum829.translatedRoot
    Elkies28.K28Z036.datum827.exponent Elkies28.K28Z036.datum828.exponent Elkies28.K28Z036.datum829.exponent
    Elkies28.K28Z036.datum827.root Elkies28.K28Z036.datum828.root Elkies28.K28Z036.datum829.root
    84244 84245 84246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum827 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum827 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum827 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum828 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum828 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum828 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum829 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum829 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum829 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147732) =
      [(84244, 2), (84245, 2), (84246, 2)])

/-- Fully split scalar CSR row 147733, above 1079999. -/
theorem row_147733 : ordinaryPi (FullData.A.row (147733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1079999) := ⟨Elkies28.K28Z036.datum831.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147733 : Fin 149155) 1079999
    Elkies28.K28Z036.datum831.translatedRoot Elkies28.K28Z036.datum832.translatedRoot Elkies28.K28Z036.datum833.translatedRoot
    Elkies28.K28Z036.datum831.exponent Elkies28.K28Z036.datum832.exponent Elkies28.K28Z036.datum833.exponent
    Elkies28.K28Z036.datum831.root Elkies28.K28Z036.datum832.root Elkies28.K28Z036.datum833.root
    84248 84249 84250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum831 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum831 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum831 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum832 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum832 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum832 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum833 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum833 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum833 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147733) =
      [(84248, 2), (84249, 2), (84250, 2)])

/-- Fully split scalar CSR row 147734, above 1080049. -/
theorem row_147734 : ordinaryPi (FullData.A.row (147734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1080049) := ⟨Elkies28.K28Z036.datum836.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147734 : Fin 149155) 1080049
    Elkies28.K28Z036.datum836.translatedRoot Elkies28.K28Z036.datum837.translatedRoot Elkies28.K28Z036.datum838.translatedRoot
    Elkies28.K28Z036.datum836.exponent Elkies28.K28Z036.datum837.exponent Elkies28.K28Z036.datum838.exponent
    Elkies28.K28Z036.datum836.root Elkies28.K28Z036.datum837.root Elkies28.K28Z036.datum838.root
    84253 84254 84255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum836 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum836 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum836 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum837 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum837 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum837 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum838 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum838 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum838 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147734) =
      [(84253, 2), (84254, 2), (84255, 2)])

/-- Fully split scalar CSR row 147735, above 1080251. -/
theorem row_147735 : ordinaryPi (FullData.A.row (147735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1080251) := ⟨Elkies28.K28Z036.datum847.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147735 : Fin 149155) 1080251
    Elkies28.K28Z036.datum847.translatedRoot Elkies28.K28Z036.datum848.translatedRoot Elkies28.K28Z036.datum849.translatedRoot
    Elkies28.K28Z036.datum847.exponent Elkies28.K28Z036.datum848.exponent Elkies28.K28Z036.datum849.exponent
    Elkies28.K28Z036.datum847.root Elkies28.K28Z036.datum848.root Elkies28.K28Z036.datum849.root
    84264 84265 84266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum847 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum847 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum847 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum848 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum848 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum848 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum849 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum849 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum849 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147735) =
      [(84264, 2), (84265, 2), (84266, 2)])

/-- Fully split scalar CSR row 147736, above 1080347. -/
theorem row_147736 : ordinaryPi (FullData.A.row (147736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1080347) := ⟨Elkies28.K28Z036.datum858.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147736 : Fin 149155) 1080347
    Elkies28.K28Z036.datum858.translatedRoot Elkies28.K28Z036.datum859.translatedRoot Elkies28.K28Z036.datum860.translatedRoot
    Elkies28.K28Z036.datum858.exponent Elkies28.K28Z036.datum859.exponent Elkies28.K28Z036.datum860.exponent
    Elkies28.K28Z036.datum858.root Elkies28.K28Z036.datum859.root Elkies28.K28Z036.datum860.root
    84275 84276 84277
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum858 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum858 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum858 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum859 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum859 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum859 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum860 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum860 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum860 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84277, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147736) =
      [(84275, 2), (84276, 2), (84277, 2)])

/-- Fully split scalar CSR row 147737, above 1080439. -/
theorem row_147737 : ordinaryPi (FullData.A.row (147737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1080439) := ⟨Elkies28.K28Z036.datum862.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147737 : Fin 149155) 1080439
    Elkies28.K28Z036.datum862.translatedRoot Elkies28.K28Z036.datum863.translatedRoot Elkies28.K28Z036.datum864.translatedRoot
    Elkies28.K28Z036.datum862.exponent Elkies28.K28Z036.datum863.exponent Elkies28.K28Z036.datum864.exponent
    Elkies28.K28Z036.datum862.root Elkies28.K28Z036.datum863.root Elkies28.K28Z036.datum864.root
    84279 84280 84281
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum862 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum862 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum862 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum863 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum863 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum863 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum864 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum864 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum864 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84281, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147737) =
      [(84279, 2), (84280, 2), (84281, 2)])

/-- Fully split scalar CSR row 147738, above 1080589. -/
theorem row_147738 : ordinaryPi (FullData.A.row (147738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1080589) := ⟨Elkies28.K28Z036.datum873.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147738 : Fin 149155) 1080589
    Elkies28.K28Z036.datum873.translatedRoot Elkies28.K28Z036.datum874.translatedRoot Elkies28.K28Z036.datum875.translatedRoot
    Elkies28.K28Z036.datum873.exponent Elkies28.K28Z036.datum874.exponent Elkies28.K28Z036.datum875.exponent
    Elkies28.K28Z036.datum873.root Elkies28.K28Z036.datum874.root Elkies28.K28Z036.datum875.root
    84290 84291 84292
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum873 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum873 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum873 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum874 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum874 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum874 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum875 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum875 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum875 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84292, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147738) =
      [(84290, 2), (84291, 2), (84292, 2)])

/-- Fully split scalar CSR row 147739, above 1080757. -/
theorem row_147739 : ordinaryPi (FullData.A.row (147739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1080757) := ⟨Elkies28.K28Z036.datum879.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147739 : Fin 149155) 1080757
    Elkies28.K28Z036.datum879.translatedRoot Elkies28.K28Z036.datum880.translatedRoot Elkies28.K28Z036.datum881.translatedRoot
    Elkies28.K28Z036.datum879.exponent Elkies28.K28Z036.datum880.exponent Elkies28.K28Z036.datum881.exponent
    Elkies28.K28Z036.datum879.root Elkies28.K28Z036.datum880.root Elkies28.K28Z036.datum881.root
    84296 84297 84298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum879 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum879 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum879 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum880 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum880 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum880 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum881 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum881 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum881 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147739) =
      [(84296, 2), (84297, 2), (84298, 2)])

/-- Fully split scalar CSR row 147740, above 1080767. -/
theorem row_147740 : ordinaryPi (FullData.A.row (147740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1080767) := ⟨Elkies28.K28Z036.datum883.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147740 : Fin 149155) 1080767
    Elkies28.K28Z036.datum883.translatedRoot Elkies28.K28Z036.datum884.translatedRoot Elkies28.K28Z036.datum885.translatedRoot
    Elkies28.K28Z036.datum883.exponent Elkies28.K28Z036.datum884.exponent Elkies28.K28Z036.datum885.exponent
    Elkies28.K28Z036.datum883.root Elkies28.K28Z036.datum884.root Elkies28.K28Z036.datum885.root
    84300 84301 84302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum883 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum883 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum883 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum884 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum884 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum884 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum885 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum885 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum885 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147740) =
      [(84300, 2), (84301, 2), (84302, 2)])

/-- Fully split scalar CSR row 147741, above 1080901. -/
theorem row_147741 : ordinaryPi (FullData.A.row (147741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1080901) := ⟨Elkies28.K28Z036.datum892.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147741 : Fin 149155) 1080901
    Elkies28.K28Z036.datum892.translatedRoot Elkies28.K28Z036.datum893.translatedRoot Elkies28.K28Z036.datum894.translatedRoot
    Elkies28.K28Z036.datum892.exponent Elkies28.K28Z036.datum893.exponent Elkies28.K28Z036.datum894.exponent
    Elkies28.K28Z036.datum892.root Elkies28.K28Z036.datum893.root Elkies28.K28Z036.datum894.root
    84309 84310 84311
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum892 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum892 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum892 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum893 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum893 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum893 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum894 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum894 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum894 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84311, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147741) =
      [(84309, 2), (84310, 2), (84311, 2)])

/-- Fully split scalar CSR row 147742, above 1080973. -/
theorem row_147742 : ordinaryPi (FullData.A.row (147742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1080973) := ⟨Elkies28.K28Z036.datum898.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147742 : Fin 149155) 1080973
    Elkies28.K28Z036.datum898.translatedRoot Elkies28.K28Z036.datum899.translatedRoot Elkies28.K28Z036.datum900.translatedRoot
    Elkies28.K28Z036.datum898.exponent Elkies28.K28Z036.datum899.exponent Elkies28.K28Z036.datum900.exponent
    Elkies28.K28Z036.datum898.root Elkies28.K28Z036.datum899.root Elkies28.K28Z036.datum900.root
    84315 84316 84317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum898 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum898 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum898 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum899 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum899 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum899 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum900 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum900 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum900 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147742) =
      [(84315, 2), (84316, 2), (84317, 2)])

/-- Fully split scalar CSR row 147743, above 1081121. -/
theorem row_147743 : ordinaryPi (FullData.A.row (147743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1081121) := ⟨Elkies28.K28Z036.datum908.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147743 : Fin 149155) 1081121
    Elkies28.K28Z036.datum908.translatedRoot Elkies28.K28Z036.datum909.translatedRoot Elkies28.K28Z036.datum910.translatedRoot
    Elkies28.K28Z036.datum908.exponent Elkies28.K28Z036.datum909.exponent Elkies28.K28Z036.datum910.exponent
    Elkies28.K28Z036.datum908.root Elkies28.K28Z036.datum909.root Elkies28.K28Z036.datum910.root
    84325 84326 84327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum908 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum908 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum908 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum909 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum909 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum909 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum910 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum910 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum910 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147743) =
      [(84325, 2), (84326, 2), (84327, 2)])

/-- Fully split scalar CSR row 147744, above 1081123. -/
theorem row_147744 : ordinaryPi (FullData.A.row (147744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1081123) := ⟨Elkies28.K28Z036.datum911.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147744 : Fin 149155) 1081123
    Elkies28.K28Z036.datum911.translatedRoot Elkies28.K28Z036.datum912.translatedRoot Elkies28.K28Z036.datum913.translatedRoot
    Elkies28.K28Z036.datum911.exponent Elkies28.K28Z036.datum912.exponent Elkies28.K28Z036.datum913.exponent
    Elkies28.K28Z036.datum911.root Elkies28.K28Z036.datum912.root Elkies28.K28Z036.datum913.root
    84328 84329 84330
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum911 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum911 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum911 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum912 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum912 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum912 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum913 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum913 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum913 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84330, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147744) =
      [(84328, 2), (84329, 2), (84330, 2)])

/-- Fully split scalar CSR row 147745, above 1081133. -/
theorem row_147745 : ordinaryPi (FullData.A.row (147745 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1081133) := ⟨Elkies28.K28Z036.datum915.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147745 : Fin 149155) 1081133
    Elkies28.K28Z036.datum915.translatedRoot Elkies28.K28Z036.datum916.translatedRoot Elkies28.K28Z036.datum917.translatedRoot
    Elkies28.K28Z036.datum915.exponent Elkies28.K28Z036.datum916.exponent Elkies28.K28Z036.datum917.exponent
    Elkies28.K28Z036.datum915.root Elkies28.K28Z036.datum916.root Elkies28.K28Z036.datum917.root
    84332 84333 84334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum915 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum915 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum915 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum916 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum916 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum916 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum917 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum917 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum917 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147745) =
      [(84332, 2), (84333, 2), (84334, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
