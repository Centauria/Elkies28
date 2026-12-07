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
/-- Fully split scalar CSR row 144846, above 846067. -/
theorem row_144846 : ordinaryPi (FullData.A.row (144846 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 846067) := ⟨Elkies28.K28Z019.datum767.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144846 : Fin 149155) 846067
    Elkies28.K28Z019.datum767.translatedRoot Elkies28.K28Z019.datum768.translatedRoot Elkies28.K28Z019.datum769.translatedRoot
    Elkies28.K28Z019.datum767.exponent Elkies28.K28Z019.datum768.exponent Elkies28.K28Z019.datum769.exponent
    Elkies28.K28Z019.datum767.root Elkies28.K28Z019.datum768.root Elkies28.K28Z019.datum769.root
    67184 67185 67186
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum767 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum767 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum767 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum768 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum768 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum768 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum769 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum769 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum769 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67186, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144846) =
      [(67184, 2), (67185, 2), (67186, 2)])

/-- Fully split scalar CSR row 144847, above 846179. -/
theorem row_144847 : ordinaryPi (FullData.A.row (144847 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 846179) := ⟨Elkies28.K28Z019.datum773.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144847 : Fin 149155) 846179
    Elkies28.K28Z019.datum773.translatedRoot Elkies28.K28Z019.datum774.translatedRoot Elkies28.K28Z019.datum775.translatedRoot
    Elkies28.K28Z019.datum773.exponent Elkies28.K28Z019.datum774.exponent Elkies28.K28Z019.datum775.exponent
    Elkies28.K28Z019.datum773.root Elkies28.K28Z019.datum774.root Elkies28.K28Z019.datum775.root
    67190 67191 67192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum773 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum773 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum773 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum774 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum774 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum774 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum775 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum775 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum775 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144847) =
      [(67190, 2), (67191, 2), (67192, 2)])

/-- Fully split scalar CSR row 144848, above 846353. -/
theorem row_144848 : ordinaryPi (FullData.A.row (144848 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 846353) := ⟨Elkies28.K28Z019.datum784.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144848 : Fin 149155) 846353
    Elkies28.K28Z019.datum784.translatedRoot Elkies28.K28Z019.datum785.translatedRoot Elkies28.K28Z019.datum786.translatedRoot
    Elkies28.K28Z019.datum784.exponent Elkies28.K28Z019.datum785.exponent Elkies28.K28Z019.datum786.exponent
    Elkies28.K28Z019.datum784.root Elkies28.K28Z019.datum785.root Elkies28.K28Z019.datum786.root
    67201 67202 67203
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum784 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum784 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum784 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum785 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum785 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum785 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum786 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum786 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum786 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67203, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144848) =
      [(67201, 2), (67202, 2), (67203, 2)])

/-- Fully split scalar CSR row 144849, above 846361. -/
theorem row_144849 : ordinaryPi (FullData.A.row (144849 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 846361) := ⟨Elkies28.K28Z019.datum787.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144849 : Fin 149155) 846361
    Elkies28.K28Z019.datum787.translatedRoot Elkies28.K28Z019.datum788.translatedRoot Elkies28.K28Z019.datum789.translatedRoot
    Elkies28.K28Z019.datum787.exponent Elkies28.K28Z019.datum788.exponent Elkies28.K28Z019.datum789.exponent
    Elkies28.K28Z019.datum787.root Elkies28.K28Z019.datum788.root Elkies28.K28Z019.datum789.root
    67204 67205 67206
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum787 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum787 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum787 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum788 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum788 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum788 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum789 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum789 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum789 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67206, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144849) =
      [(67204, 2), (67205, 2), (67206, 2)])

/-- Fully split scalar CSR row 144850, above 846499. -/
theorem row_144850 : ordinaryPi (FullData.A.row (144850 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 846499) := ⟨Elkies28.K28Z019.datum797.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144850 : Fin 149155) 846499
    Elkies28.K28Z019.datum797.translatedRoot Elkies28.K28Z019.datum798.translatedRoot Elkies28.K28Z019.datum799.translatedRoot
    Elkies28.K28Z019.datum797.exponent Elkies28.K28Z019.datum798.exponent Elkies28.K28Z019.datum799.exponent
    Elkies28.K28Z019.datum797.root Elkies28.K28Z019.datum798.root Elkies28.K28Z019.datum799.root
    67214 67215 67216
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum797 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum797 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum797 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum798 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum798 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum798 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum799 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum799 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum799 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67216, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144850) =
      [(67214, 2), (67215, 2), (67216, 2)])

/-- Fully split scalar CSR row 144851, above 846661. -/
theorem row_144851 : ordinaryPi (FullData.A.row (144851 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 846661) := ⟨Elkies28.K28Z019.datum804.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144851 : Fin 149155) 846661
    Elkies28.K28Z019.datum804.translatedRoot Elkies28.K28Z019.datum805.translatedRoot Elkies28.K28Z019.datum806.translatedRoot
    Elkies28.K28Z019.datum804.exponent Elkies28.K28Z019.datum805.exponent Elkies28.K28Z019.datum806.exponent
    Elkies28.K28Z019.datum804.root Elkies28.K28Z019.datum805.root Elkies28.K28Z019.datum806.root
    67221 67222 67223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum804 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum804 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum804 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum805 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum805 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum805 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum806 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum806 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum806 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144851) =
      [(67221, 2), (67222, 2), (67223, 2)])

/-- Fully split scalar CSR row 144852, above 846667. -/
theorem row_144852 : ordinaryPi (FullData.A.row (144852 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 846667) := ⟨Elkies28.K28Z019.datum807.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144852 : Fin 149155) 846667
    Elkies28.K28Z019.datum807.translatedRoot Elkies28.K28Z019.datum808.translatedRoot Elkies28.K28Z019.datum809.translatedRoot
    Elkies28.K28Z019.datum807.exponent Elkies28.K28Z019.datum808.exponent Elkies28.K28Z019.datum809.exponent
    Elkies28.K28Z019.datum807.root Elkies28.K28Z019.datum808.root Elkies28.K28Z019.datum809.root
    67224 67225 67226
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum807 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum807 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum807 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum808 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum808 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum808 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum809 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum809 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum809 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67226, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144852) =
      [(67224, 2), (67225, 2), (67226, 2)])

/-- Fully split scalar CSR row 144853, above 846721. -/
theorem row_144853 : ordinaryPi (FullData.A.row (144853 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 846721) := ⟨Elkies28.K28Z019.datum812.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144853 : Fin 149155) 846721
    Elkies28.K28Z019.datum812.translatedRoot Elkies28.K28Z019.datum813.translatedRoot Elkies28.K28Z019.datum814.translatedRoot
    Elkies28.K28Z019.datum812.exponent Elkies28.K28Z019.datum813.exponent Elkies28.K28Z019.datum814.exponent
    Elkies28.K28Z019.datum812.root Elkies28.K28Z019.datum813.root Elkies28.K28Z019.datum814.root
    67229 67230 67231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum812 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum812 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum812 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum813 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum813 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum813 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum814 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum814 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum814 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144853) =
      [(67229, 2), (67230, 2), (67231, 2)])

/-- Fully split scalar CSR row 144854, above 846823. -/
theorem row_144854 : ordinaryPi (FullData.A.row (144854 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 846823) := ⟨Elkies28.K28Z019.datum815.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144854 : Fin 149155) 846823
    Elkies28.K28Z019.datum815.translatedRoot Elkies28.K28Z019.datum816.translatedRoot Elkies28.K28Z019.datum817.translatedRoot
    Elkies28.K28Z019.datum815.exponent Elkies28.K28Z019.datum816.exponent Elkies28.K28Z019.datum817.exponent
    Elkies28.K28Z019.datum815.root Elkies28.K28Z019.datum816.root Elkies28.K28Z019.datum817.root
    67232 67233 67234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum815 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum815 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum815 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum816 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum816 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum816 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum817 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum817 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum817 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144854) =
      [(67232, 2), (67233, 2), (67234, 2)])

/-- Fully split scalar CSR row 144855, above 846851. -/
theorem row_144855 : ordinaryPi (FullData.A.row (144855 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 846851) := ⟨Elkies28.K28Z019.datum819.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144855 : Fin 149155) 846851
    Elkies28.K28Z019.datum819.translatedRoot Elkies28.K28Z019.datum820.translatedRoot Elkies28.K28Z019.datum821.translatedRoot
    Elkies28.K28Z019.datum819.exponent Elkies28.K28Z019.datum820.exponent Elkies28.K28Z019.datum821.exponent
    Elkies28.K28Z019.datum819.root Elkies28.K28Z019.datum820.root Elkies28.K28Z019.datum821.root
    67236 67237 67238
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum819 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum819 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum819 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum820 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum820 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum820 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum821 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum821 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum821 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67238, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144855) =
      [(67236, 2), (67237, 2), (67238, 2)])

/-- Fully split scalar CSR row 144856, above 846877. -/
theorem row_144856 : ordinaryPi (FullData.A.row (144856 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 846877) := ⟨Elkies28.K28Z019.datum824.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144856 : Fin 149155) 846877
    Elkies28.K28Z019.datum824.translatedRoot Elkies28.K28Z019.datum825.translatedRoot Elkies28.K28Z019.datum826.translatedRoot
    Elkies28.K28Z019.datum824.exponent Elkies28.K28Z019.datum825.exponent Elkies28.K28Z019.datum826.exponent
    Elkies28.K28Z019.datum824.root Elkies28.K28Z019.datum825.root Elkies28.K28Z019.datum826.root
    67241 67242 67243
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum824 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum824 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum824 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum825 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum825 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum825 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum826 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum826 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum826 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67243, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144856) =
      [(67241, 2), (67242, 2), (67243, 2)])

/-- Fully split scalar CSR row 144857, above 846943. -/
theorem row_144857 : ordinaryPi (FullData.A.row (144857 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 846943) := ⟨Elkies28.K28Z019.datum829.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144857 : Fin 149155) 846943
    Elkies28.K28Z019.datum829.translatedRoot Elkies28.K28Z019.datum830.translatedRoot Elkies28.K28Z019.datum831.translatedRoot
    Elkies28.K28Z019.datum829.exponent Elkies28.K28Z019.datum830.exponent Elkies28.K28Z019.datum831.exponent
    Elkies28.K28Z019.datum829.root Elkies28.K28Z019.datum830.root Elkies28.K28Z019.datum831.root
    67246 67247 67248
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum829 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum829 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum829 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum830 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum830 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum830 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum831 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum831 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum831 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67248, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144857) =
      [(67246, 2), (67247, 2), (67248, 2)])

/-- Fully split scalar CSR row 144858, above 846977. -/
theorem row_144858 : ordinaryPi (FullData.A.row (144858 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 846977) := ⟨Elkies28.K28Z019.datum835.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144858 : Fin 149155) 846977
    Elkies28.K28Z019.datum835.translatedRoot Elkies28.K28Z019.datum836.translatedRoot Elkies28.K28Z019.datum837.translatedRoot
    Elkies28.K28Z019.datum835.exponent Elkies28.K28Z019.datum836.exponent Elkies28.K28Z019.datum837.exponent
    Elkies28.K28Z019.datum835.root Elkies28.K28Z019.datum836.root Elkies28.K28Z019.datum837.root
    67252 67253 67254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum835 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum835 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum835 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum836 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum836 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum836 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum837 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum837 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum837 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144858) =
      [(67252, 2), (67253, 2), (67254, 2)])

/-- Fully split scalar CSR row 144859, above 847193. -/
theorem row_144859 : ordinaryPi (FullData.A.row (144859 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 847193) := ⟨Elkies28.K28Z019.datum848.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144859 : Fin 149155) 847193
    Elkies28.K28Z019.datum848.translatedRoot Elkies28.K28Z019.datum849.translatedRoot Elkies28.K28Z019.datum850.translatedRoot
    Elkies28.K28Z019.datum848.exponent Elkies28.K28Z019.datum849.exponent Elkies28.K28Z019.datum850.exponent
    Elkies28.K28Z019.datum848.root Elkies28.K28Z019.datum849.root Elkies28.K28Z019.datum850.root
    67265 67266 67267
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum848 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum848 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum848 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum849 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum849 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum849 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum850 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum850 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum850 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67267, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144859) =
      [(67265, 2), (67266, 2), (67267, 2)])

/-- Fully split scalar CSR row 144860, above 847237. -/
theorem row_144860 : ordinaryPi (FullData.A.row (144860 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 847237) := ⟨Elkies28.K28Z019.datum853.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144860 : Fin 149155) 847237
    Elkies28.K28Z019.datum853.translatedRoot Elkies28.K28Z019.datum854.translatedRoot Elkies28.K28Z019.datum855.translatedRoot
    Elkies28.K28Z019.datum853.exponent Elkies28.K28Z019.datum854.exponent Elkies28.K28Z019.datum855.exponent
    Elkies28.K28Z019.datum853.root Elkies28.K28Z019.datum854.root Elkies28.K28Z019.datum855.root
    67270 67271 67272
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum853 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum853 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum853 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum854 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum854 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum854 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum855 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum855 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum855 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67272, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144860) =
      [(67270, 2), (67271, 2), (67272, 2)])

/-- Fully split scalar CSR row 144861, above 847309. -/
theorem row_144861 : ordinaryPi (FullData.A.row (144861 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 847309) := ⟨Elkies28.K28Z019.datum861.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144861 : Fin 149155) 847309
    Elkies28.K28Z019.datum861.translatedRoot Elkies28.K28Z019.datum862.translatedRoot Elkies28.K28Z019.datum863.translatedRoot
    Elkies28.K28Z019.datum861.exponent Elkies28.K28Z019.datum862.exponent Elkies28.K28Z019.datum863.exponent
    Elkies28.K28Z019.datum861.root Elkies28.K28Z019.datum862.root Elkies28.K28Z019.datum863.root
    67278 67279 67280
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum861 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum861 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum861 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum862 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum862 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum862 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum863 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum863 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum863 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67280, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144861) =
      [(67278, 2), (67279, 2), (67280, 2)])

/-- Fully split scalar CSR row 144862, above 847367. -/
theorem row_144862 : ordinaryPi (FullData.A.row (144862 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 847367) := ⟨Elkies28.K28Z019.datum866.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144862 : Fin 149155) 847367
    Elkies28.K28Z019.datum866.translatedRoot Elkies28.K28Z019.datum867.translatedRoot Elkies28.K28Z019.datum868.translatedRoot
    Elkies28.K28Z019.datum866.exponent Elkies28.K28Z019.datum867.exponent Elkies28.K28Z019.datum868.exponent
    Elkies28.K28Z019.datum866.root Elkies28.K28Z019.datum867.root Elkies28.K28Z019.datum868.root
    67283 67284 67285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum866 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum866 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum866 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum867 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum867 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum867 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum868 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum868 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum868 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144862) =
      [(67283, 2), (67284, 2), (67285, 2)])

/-- Fully split scalar CSR row 144863, above 847537. -/
theorem row_144863 : ordinaryPi (FullData.A.row (144863 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 847537) := ⟨Elkies28.K28Z019.datum875.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144863 : Fin 149155) 847537
    Elkies28.K28Z019.datum875.translatedRoot Elkies28.K28Z019.datum876.translatedRoot Elkies28.K28Z019.datum877.translatedRoot
    Elkies28.K28Z019.datum875.exponent Elkies28.K28Z019.datum876.exponent Elkies28.K28Z019.datum877.exponent
    Elkies28.K28Z019.datum875.root Elkies28.K28Z019.datum876.root Elkies28.K28Z019.datum877.root
    67292 67293 67294
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum875 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum875 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum875 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum876 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum876 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum876 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum877 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum877 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum877 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67294, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144863) =
      [(67292, 2), (67293, 2), (67294, 2)])

/-- Fully split scalar CSR row 144864, above 847657. -/
theorem row_144864 : ordinaryPi (FullData.A.row (144864 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 847657) := ⟨Elkies28.K28Z019.datum881.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144864 : Fin 149155) 847657
    Elkies28.K28Z019.datum881.translatedRoot Elkies28.K28Z019.datum882.translatedRoot Elkies28.K28Z019.datum883.translatedRoot
    Elkies28.K28Z019.datum881.exponent Elkies28.K28Z019.datum882.exponent Elkies28.K28Z019.datum883.exponent
    Elkies28.K28Z019.datum881.root Elkies28.K28Z019.datum882.root Elkies28.K28Z019.datum883.root
    67298 67299 67300
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum881 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum881 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum881 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum882 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum882 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum882 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum883 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum883 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum883 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67300, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144864) =
      [(67298, 2), (67299, 2), (67300, 2)])

/-- Fully split scalar CSR row 144865, above 847727. -/
theorem row_144865 : ordinaryPi (FullData.A.row (144865 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 847727) := ⟨Elkies28.K28Z019.datum887.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144865 : Fin 149155) 847727
    Elkies28.K28Z019.datum887.translatedRoot Elkies28.K28Z019.datum888.translatedRoot Elkies28.K28Z019.datum889.translatedRoot
    Elkies28.K28Z019.datum887.exponent Elkies28.K28Z019.datum888.exponent Elkies28.K28Z019.datum889.exponent
    Elkies28.K28Z019.datum887.root Elkies28.K28Z019.datum888.root Elkies28.K28Z019.datum889.root
    67304 67305 67306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum887 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum887 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum887 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum888 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum888 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum888 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum889 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum889 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum889 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144865) =
      [(67304, 2), (67305, 2), (67306, 2)])

/-- Fully split scalar CSR row 144866, above 847787. -/
theorem row_144866 : ordinaryPi (FullData.A.row (144866 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 847787) := ⟨Elkies28.K28Z019.datum891.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144866 : Fin 149155) 847787
    Elkies28.K28Z019.datum891.translatedRoot Elkies28.K28Z019.datum892.translatedRoot Elkies28.K28Z019.datum893.translatedRoot
    Elkies28.K28Z019.datum891.exponent Elkies28.K28Z019.datum892.exponent Elkies28.K28Z019.datum893.exponent
    Elkies28.K28Z019.datum891.root Elkies28.K28Z019.datum892.root Elkies28.K28Z019.datum893.root
    67308 67309 67310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum891 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum891 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum891 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum892 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum892 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum892 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum893 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum893 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum893 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144866) =
      [(67308, 2), (67309, 2), (67310, 2)])

/-- Fully split scalar CSR row 144867, above 847817. -/
theorem row_144867 : ordinaryPi (FullData.A.row (144867 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 847817) := ⟨Elkies28.K28Z019.datum895.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144867 : Fin 149155) 847817
    Elkies28.K28Z019.datum895.translatedRoot Elkies28.K28Z019.datum896.translatedRoot Elkies28.K28Z019.datum897.translatedRoot
    Elkies28.K28Z019.datum895.exponent Elkies28.K28Z019.datum896.exponent Elkies28.K28Z019.datum897.exponent
    Elkies28.K28Z019.datum895.root Elkies28.K28Z019.datum896.root Elkies28.K28Z019.datum897.root
    67312 67313 67314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum895 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum895 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum895 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum896 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum896 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum896 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum897 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum897 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum897 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144867) =
      [(67312, 2), (67313, 2), (67314, 2)])

/-- Fully split scalar CSR row 144868, above 847969. -/
theorem row_144868 : ordinaryPi (FullData.A.row (144868 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 847969) := ⟨Elkies28.K28Z019.datum904.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144868 : Fin 149155) 847969
    Elkies28.K28Z019.datum904.translatedRoot Elkies28.K28Z019.datum905.translatedRoot Elkies28.K28Z019.datum906.translatedRoot
    Elkies28.K28Z019.datum904.exponent Elkies28.K28Z019.datum905.exponent Elkies28.K28Z019.datum906.exponent
    Elkies28.K28Z019.datum904.root Elkies28.K28Z019.datum905.root Elkies28.K28Z019.datum906.root
    67321 67322 67323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum904 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum904 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum904 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum905 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum905 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum905 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum906 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum906 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum906 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144868) =
      [(67321, 2), (67322, 2), (67323, 2)])

/-- Fully split scalar CSR row 144869, above 848017. -/
theorem row_144869 : ordinaryPi (FullData.A.row (144869 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 848017) := ⟨Elkies28.K28Z019.datum908.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144869 : Fin 149155) 848017
    Elkies28.K28Z019.datum908.translatedRoot Elkies28.K28Z019.datum909.translatedRoot Elkies28.K28Z019.datum910.translatedRoot
    Elkies28.K28Z019.datum908.exponent Elkies28.K28Z019.datum909.exponent Elkies28.K28Z019.datum910.exponent
    Elkies28.K28Z019.datum908.root Elkies28.K28Z019.datum909.root Elkies28.K28Z019.datum910.root
    67325 67326 67327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum908 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum908 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum908 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum909 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum909 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum909 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum910 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum910 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum910 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144869) =
      [(67325, 2), (67326, 2), (67327, 2)])

/-- Fully split scalar CSR row 144870, above 848119. -/
theorem row_144870 : ordinaryPi (FullData.A.row (144870 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 848119) := ⟨Elkies28.K28Z019.datum913.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144870 : Fin 149155) 848119
    Elkies28.K28Z019.datum913.translatedRoot Elkies28.K28Z019.datum914.translatedRoot Elkies28.K28Z019.datum915.translatedRoot
    Elkies28.K28Z019.datum913.exponent Elkies28.K28Z019.datum914.exponent Elkies28.K28Z019.datum915.exponent
    Elkies28.K28Z019.datum913.root Elkies28.K28Z019.datum914.root Elkies28.K28Z019.datum915.root
    67330 67331 67332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum913 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum913 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum913 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum914 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum914 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum914 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum915 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum915 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum915 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144870) =
      [(67330, 2), (67331, 2), (67332, 2)])

/-- Fully split scalar CSR row 144871, above 848149. -/
theorem row_144871 : ordinaryPi (FullData.A.row (144871 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 848149) := ⟨Elkies28.K28Z019.datum918.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144871 : Fin 149155) 848149
    Elkies28.K28Z019.datum918.translatedRoot Elkies28.K28Z019.datum919.translatedRoot Elkies28.K28Z019.datum920.translatedRoot
    Elkies28.K28Z019.datum918.exponent Elkies28.K28Z019.datum919.exponent Elkies28.K28Z019.datum920.exponent
    Elkies28.K28Z019.datum918.root Elkies28.K28Z019.datum919.root Elkies28.K28Z019.datum920.root
    67335 67336 67337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum918 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum918 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum918 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum919 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum919 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum919 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum920 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum920 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum920 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144871) =
      [(67335, 2), (67336, 2), (67337, 2)])

/-- Fully split scalar CSR row 144872, above 848173. -/
theorem row_144872 : ordinaryPi (FullData.A.row (144872 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 848173) := ⟨Elkies28.K28Z019.datum921.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144872 : Fin 149155) 848173
    Elkies28.K28Z019.datum921.translatedRoot Elkies28.K28Z019.datum922.translatedRoot Elkies28.K28Z019.datum923.translatedRoot
    Elkies28.K28Z019.datum921.exponent Elkies28.K28Z019.datum922.exponent Elkies28.K28Z019.datum923.exponent
    Elkies28.K28Z019.datum921.root Elkies28.K28Z019.datum922.root Elkies28.K28Z019.datum923.root
    67338 67339 67340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum921 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum921 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum921 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum922 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum922 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum922 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum923 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum923 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum923 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144872) =
      [(67338, 2), (67339, 2), (67340, 2)])

/-- Fully split scalar CSR row 144873, above 848203. -/
theorem row_144873 : ordinaryPi (FullData.A.row (144873 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 848203) := ⟨Elkies28.K28Z019.datum924.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144873 : Fin 149155) 848203
    Elkies28.K28Z019.datum924.translatedRoot Elkies28.K28Z019.datum925.translatedRoot Elkies28.K28Z019.datum926.translatedRoot
    Elkies28.K28Z019.datum924.exponent Elkies28.K28Z019.datum925.exponent Elkies28.K28Z019.datum926.exponent
    Elkies28.K28Z019.datum924.root Elkies28.K28Z019.datum925.root Elkies28.K28Z019.datum926.root
    67341 67342 67343
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum924 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum924 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum924 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum925 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum925 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum925 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum926 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum926 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum926 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67343, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144873) =
      [(67341, 2), (67342, 2), (67343, 2)])

/-- Fully split scalar CSR row 144874, above 848383. -/
theorem row_144874 : ordinaryPi (FullData.A.row (144874 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 848383) := ⟨Elkies28.K28Z019.datum935.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144874 : Fin 149155) 848383
    Elkies28.K28Z019.datum935.translatedRoot Elkies28.K28Z019.datum936.translatedRoot Elkies28.K28Z019.datum937.translatedRoot
    Elkies28.K28Z019.datum935.exponent Elkies28.K28Z019.datum936.exponent Elkies28.K28Z019.datum937.exponent
    Elkies28.K28Z019.datum935.root Elkies28.K28Z019.datum936.root Elkies28.K28Z019.datum937.root
    67352 67353 67354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum935 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum935 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum935 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum936 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum936 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum936 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum937 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum937 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum937 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144874) =
      [(67352, 2), (67353, 2), (67354, 2)])

/-- Fully split scalar CSR row 144875, above 848423. -/
theorem row_144875 : ordinaryPi (FullData.A.row (144875 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 848423) := ⟨Elkies28.K28Z019.datum939.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144875 : Fin 149155) 848423
    Elkies28.K28Z019.datum939.translatedRoot Elkies28.K28Z019.datum940.translatedRoot Elkies28.K28Z019.datum941.translatedRoot
    Elkies28.K28Z019.datum939.exponent Elkies28.K28Z019.datum940.exponent Elkies28.K28Z019.datum941.exponent
    Elkies28.K28Z019.datum939.root Elkies28.K28Z019.datum940.root Elkies28.K28Z019.datum941.root
    67356 67357 67358
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum939 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum939 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum939 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum940 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum940 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum940 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum941 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum941 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum941 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67358, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144875) =
      [(67356, 2), (67357, 2), (67358, 2)])

/-- Fully split scalar CSR row 144876, above 848531. -/
theorem row_144876 : ordinaryPi (FullData.A.row (144876 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 848531) := ⟨Elkies28.K28Z019.datum947.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144876 : Fin 149155) 848531
    Elkies28.K28Z019.datum947.translatedRoot Elkies28.K28Z019.datum948.translatedRoot Elkies28.K28Z019.datum949.translatedRoot
    Elkies28.K28Z019.datum947.exponent Elkies28.K28Z019.datum948.exponent Elkies28.K28Z019.datum949.exponent
    Elkies28.K28Z019.datum947.root Elkies28.K28Z019.datum948.root Elkies28.K28Z019.datum949.root
    67364 67365 67366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum947 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum947 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum947 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum948 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum948 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum948 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum949 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum949 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum949 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144876) =
      [(67364, 2), (67365, 2), (67366, 2)])

/-- Fully split scalar CSR row 144877, above 848671. -/
theorem row_144877 : ordinaryPi (FullData.A.row (144877 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 848671) := ⟨Elkies28.K28Z019.datum955.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144877 : Fin 149155) 848671
    Elkies28.K28Z019.datum955.translatedRoot Elkies28.K28Z019.datum956.translatedRoot Elkies28.K28Z019.datum957.translatedRoot
    Elkies28.K28Z019.datum955.exponent Elkies28.K28Z019.datum956.exponent Elkies28.K28Z019.datum957.exponent
    Elkies28.K28Z019.datum955.root Elkies28.K28Z019.datum956.root Elkies28.K28Z019.datum957.root
    67372 67373 67374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum955 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum955 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum955 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum956 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum956 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum956 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum957 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum957 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum957 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144877) =
      [(67372, 2), (67373, 2), (67374, 2)])

/-- Fully split scalar CSR row 144878, above 848681. -/
theorem row_144878 : ordinaryPi (FullData.A.row (144878 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 848681) := ⟨Elkies28.K28Z019.datum958.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144878 : Fin 149155) 848681
    Elkies28.K28Z019.datum958.translatedRoot Elkies28.K28Z019.datum959.translatedRoot Elkies28.K28Z019.datum960.translatedRoot
    Elkies28.K28Z019.datum958.exponent Elkies28.K28Z019.datum959.exponent Elkies28.K28Z019.datum960.exponent
    Elkies28.K28Z019.datum958.root Elkies28.K28Z019.datum959.root Elkies28.K28Z019.datum960.root
    67375 67376 67377
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum958 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum958 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum958 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum959 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum959 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum959 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum960 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum960 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum960 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67377, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144878) =
      [(67375, 2), (67376, 2), (67377, 2)])

/-- Fully split scalar CSR row 144879, above 848699. -/
theorem row_144879 : ordinaryPi (FullData.A.row (144879 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 848699) := ⟨Elkies28.K28Z019.datum961.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144879 : Fin 149155) 848699
    Elkies28.K28Z019.datum961.translatedRoot Elkies28.K28Z019.datum962.translatedRoot Elkies28.K28Z019.datum963.translatedRoot
    Elkies28.K28Z019.datum961.exponent Elkies28.K28Z019.datum962.exponent Elkies28.K28Z019.datum963.exponent
    Elkies28.K28Z019.datum961.root Elkies28.K28Z019.datum962.root Elkies28.K28Z019.datum963.root
    67378 67379 67380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum961 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum961 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum961 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum962 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum962 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum962 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum963 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum963 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum963 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144879) =
      [(67378, 2), (67379, 2), (67380, 2)])

/-- Fully split scalar CSR row 144880, above 848879. -/
theorem row_144880 : ordinaryPi (FullData.A.row (144880 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 848879) := ⟨Elkies28.K28Z019.datum974.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144880 : Fin 149155) 848879
    Elkies28.K28Z019.datum974.translatedRoot Elkies28.K28Z019.datum975.translatedRoot Elkies28.K28Z019.datum976.translatedRoot
    Elkies28.K28Z019.datum974.exponent Elkies28.K28Z019.datum975.exponent Elkies28.K28Z019.datum976.exponent
    Elkies28.K28Z019.datum974.root Elkies28.K28Z019.datum975.root Elkies28.K28Z019.datum976.root
    67391 67392 67393
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum974 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum974 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum974 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum975 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum975 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum975 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum976 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum976 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum976 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67393, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144880) =
      [(67391, 2), (67392, 2), (67393, 2)])

/-- Fully split scalar CSR row 144881, above 848983. -/
theorem row_144881 : ordinaryPi (FullData.A.row (144881 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 848983) := ⟨Elkies28.K28Z019.datum982.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144881 : Fin 149155) 848983
    Elkies28.K28Z019.datum982.translatedRoot Elkies28.K28Z019.datum983.translatedRoot Elkies28.K28Z019.datum984.translatedRoot
    Elkies28.K28Z019.datum982.exponent Elkies28.K28Z019.datum983.exponent Elkies28.K28Z019.datum984.exponent
    Elkies28.K28Z019.datum982.root Elkies28.K28Z019.datum983.root Elkies28.K28Z019.datum984.root
    67399 67400 67401
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum982 ∈ Elkies28.K28C336.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum982 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum982 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum983 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum983 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum983 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum984 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum984 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum984 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67401, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144881) =
      [(67399, 2), (67400, 2), (67401, 2)])

/-- Fully split scalar CSR row 144882, above 849049. -/
theorem row_144882 : ordinaryPi (FullData.A.row (144882 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 849049) := ⟨Elkies28.K28Z019.datum986.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144882 : Fin 149155) 849049
    Elkies28.K28Z019.datum986.translatedRoot Elkies28.K28Z019.datum987.translatedRoot Elkies28.K28Z019.datum988.translatedRoot
    Elkies28.K28Z019.datum986.exponent Elkies28.K28Z019.datum987.exponent Elkies28.K28Z019.datum988.exponent
    Elkies28.K28Z019.datum986.root Elkies28.K28Z019.datum987.root Elkies28.K28Z019.datum988.root
    67403 67404 67405
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum986 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum986 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum986 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum987 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum987 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum987 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum988 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum988 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum988 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67405, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144882) =
      [(67403, 2), (67404, 2), (67405, 2)])

/-- Fully split scalar CSR row 144883, above 849097. -/
theorem row_144883 : ordinaryPi (FullData.A.row (144883 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 849097) := ⟨Elkies28.K28Z019.datum990.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144883 : Fin 149155) 849097
    Elkies28.K28Z019.datum990.translatedRoot Elkies28.K28Z019.datum991.translatedRoot Elkies28.K28Z019.datum992.translatedRoot
    Elkies28.K28Z019.datum990.exponent Elkies28.K28Z019.datum991.exponent Elkies28.K28Z019.datum992.exponent
    Elkies28.K28Z019.datum990.root Elkies28.K28Z019.datum991.root Elkies28.K28Z019.datum992.root
    67407 67408 67409
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum990 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum990 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum990 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum991 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum991 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum991 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum992 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum992 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum992 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67409, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144883) =
      [(67407, 2), (67408, 2), (67409, 2)])

/-- Fully split scalar CSR row 144884, above 849143. -/
theorem row_144884 : ordinaryPi (FullData.A.row (144884 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 849143) := ⟨Elkies28.K28Z019.datum996.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144884 : Fin 149155) 849143
    Elkies28.K28Z019.datum996.translatedRoot Elkies28.K28Z019.datum997.translatedRoot Elkies28.K28Z019.datum998.translatedRoot
    Elkies28.K28Z019.datum996.exponent Elkies28.K28Z019.datum997.exponent Elkies28.K28Z019.datum998.exponent
    Elkies28.K28Z019.datum996.root Elkies28.K28Z019.datum997.root Elkies28.K28Z019.datum998.root
    67413 67414 67415
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum996 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum996 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum996 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum997 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum997 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum997 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum998 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum998 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum998 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67415, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144884) =
      [(67413, 2), (67414, 2), (67415, 2)])

/-- Fully split scalar CSR row 144885, above 849203. -/
theorem row_144885 : ordinaryPi (FullData.A.row (144885 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 849203) := ⟨Elkies28.K28Z020.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144885 : Fin 149155) 849203
    Elkies28.K28Z020.datum002.translatedRoot Elkies28.K28Z020.datum003.translatedRoot Elkies28.K28Z020.datum004.translatedRoot
    Elkies28.K28Z020.datum002.exponent Elkies28.K28Z020.datum003.exponent Elkies28.K28Z020.datum004.exponent
    Elkies28.K28Z020.datum002.root Elkies28.K28Z020.datum003.root Elkies28.K28Z020.datum004.root
    67419 67420 67421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum002 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum002 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum002 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum003 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum003 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum003 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum004 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum004 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum004 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144885) =
      [(67419, 2), (67420, 2), (67421, 2)])

/-- Fully split scalar CSR row 144886, above 849301. -/
theorem row_144886 : ordinaryPi (FullData.A.row (144886 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 849301) := ⟨Elkies28.K28Z020.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144886 : Fin 149155) 849301
    Elkies28.K28Z020.datum006.translatedRoot Elkies28.K28Z020.datum007.translatedRoot Elkies28.K28Z020.datum008.translatedRoot
    Elkies28.K28Z020.datum006.exponent Elkies28.K28Z020.datum007.exponent Elkies28.K28Z020.datum008.exponent
    Elkies28.K28Z020.datum006.root Elkies28.K28Z020.datum007.root Elkies28.K28Z020.datum008.root
    67423 67424 67425
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum006 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum006 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum006 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum007 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum007 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum007 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum008 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum008 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum008 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67425, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144886) =
      [(67423, 2), (67424, 2), (67425, 2)])

/-- Fully split scalar CSR row 144887, above 849461. -/
theorem row_144887 : ordinaryPi (FullData.A.row (144887 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 849461) := ⟨Elkies28.K28Z020.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144887 : Fin 149155) 849461
    Elkies28.K28Z020.datum014.translatedRoot Elkies28.K28Z020.datum015.translatedRoot Elkies28.K28Z020.datum016.translatedRoot
    Elkies28.K28Z020.datum014.exponent Elkies28.K28Z020.datum015.exponent Elkies28.K28Z020.datum016.exponent
    Elkies28.K28Z020.datum014.root Elkies28.K28Z020.datum015.root Elkies28.K28Z020.datum016.root
    67431 67432 67433
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum014 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum014 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum014 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum015 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum015 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum015 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum016 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum016 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum016 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67433, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144887) =
      [(67431, 2), (67432, 2), (67433, 2)])

/-- Fully split scalar CSR row 144888, above 849593. -/
theorem row_144888 : ordinaryPi (FullData.A.row (144888 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 849593) := ⟨Elkies28.K28Z020.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144888 : Fin 149155) 849593
    Elkies28.K28Z020.datum020.translatedRoot Elkies28.K28Z020.datum021.translatedRoot Elkies28.K28Z020.datum022.translatedRoot
    Elkies28.K28Z020.datum020.exponent Elkies28.K28Z020.datum021.exponent Elkies28.K28Z020.datum022.exponent
    Elkies28.K28Z020.datum020.root Elkies28.K28Z020.datum021.root Elkies28.K28Z020.datum022.root
    67437 67438 67439
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum020 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum020 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum020 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum021 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum021 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum021 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum022 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum022 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum022 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67439, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144888) =
      [(67437, 2), (67438, 2), (67439, 2)])

/-- Fully split scalar CSR row 144889, above 849731. -/
theorem row_144889 : ordinaryPi (FullData.A.row (144889 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 849731) := ⟨Elkies28.K28Z020.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144889 : Fin 149155) 849731
    Elkies28.K28Z020.datum028.translatedRoot Elkies28.K28Z020.datum029.translatedRoot Elkies28.K28Z020.datum030.translatedRoot
    Elkies28.K28Z020.datum028.exponent Elkies28.K28Z020.datum029.exponent Elkies28.K28Z020.datum030.exponent
    Elkies28.K28Z020.datum028.root Elkies28.K28Z020.datum029.root Elkies28.K28Z020.datum030.root
    67445 67446 67447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum028 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum028 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum028 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum029 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum029 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum029 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum030 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum030 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum030 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144889) =
      [(67445, 2), (67446, 2), (67447, 2)])

/-- Fully split scalar CSR row 144890, above 850121. -/
theorem row_144890 : ordinaryPi (FullData.A.row (144890 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 850121) := ⟨Elkies28.K28Z020.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144890 : Fin 149155) 850121
    Elkies28.K28Z020.datum049.translatedRoot Elkies28.K28Z020.datum050.translatedRoot Elkies28.K28Z020.datum051.translatedRoot
    Elkies28.K28Z020.datum049.exponent Elkies28.K28Z020.datum050.exponent Elkies28.K28Z020.datum051.exponent
    Elkies28.K28Z020.datum049.root Elkies28.K28Z020.datum050.root Elkies28.K28Z020.datum051.root
    67466 67467 67468
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum049 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum049 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum049 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum050 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum050 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum050 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum051 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum051 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum051 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67468, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144890) =
      [(67466, 2), (67467, 2), (67468, 2)])

/-- Fully split scalar CSR row 144891, above 850243. -/
theorem row_144891 : ordinaryPi (FullData.A.row (144891 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 850243) := ⟨Elkies28.K28Z020.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144891 : Fin 149155) 850243
    Elkies28.K28Z020.datum056.translatedRoot Elkies28.K28Z020.datum057.translatedRoot Elkies28.K28Z020.datum058.translatedRoot
    Elkies28.K28Z020.datum056.exponent Elkies28.K28Z020.datum057.exponent Elkies28.K28Z020.datum058.exponent
    Elkies28.K28Z020.datum056.root Elkies28.K28Z020.datum057.root Elkies28.K28Z020.datum058.root
    67473 67474 67475
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum056 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum056 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum056 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum057 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum057 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum057 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum058 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum058 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum058 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67475, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144891) =
      [(67473, 2), (67474, 2), (67475, 2)])

/-- Fully split scalar CSR row 144892, above 850331. -/
theorem row_144892 : ordinaryPi (FullData.A.row (144892 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 850331) := ⟨Elkies28.K28Z020.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144892 : Fin 149155) 850331
    Elkies28.K28Z020.datum062.translatedRoot Elkies28.K28Z020.datum063.translatedRoot Elkies28.K28Z020.datum064.translatedRoot
    Elkies28.K28Z020.datum062.exponent Elkies28.K28Z020.datum063.exponent Elkies28.K28Z020.datum064.exponent
    Elkies28.K28Z020.datum062.root Elkies28.K28Z020.datum063.root Elkies28.K28Z020.datum064.root
    67479 67480 67481
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum062 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum062 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum062 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum063 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum063 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum063 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum064 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum064 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum064 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67481, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144892) =
      [(67479, 2), (67480, 2), (67481, 2)])

/-- Fully split scalar CSR row 144893, above 850337. -/
theorem row_144893 : ordinaryPi (FullData.A.row (144893 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 850337) := ⟨Elkies28.K28Z020.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144893 : Fin 149155) 850337
    Elkies28.K28Z020.datum065.translatedRoot Elkies28.K28Z020.datum066.translatedRoot Elkies28.K28Z020.datum067.translatedRoot
    Elkies28.K28Z020.datum065.exponent Elkies28.K28Z020.datum066.exponent Elkies28.K28Z020.datum067.exponent
    Elkies28.K28Z020.datum065.root Elkies28.K28Z020.datum066.root Elkies28.K28Z020.datum067.root
    67482 67483 67484
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum065 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum065 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum065 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum066 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum066 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum066 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum067 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum067 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum067 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67484, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144893) =
      [(67482, 2), (67483, 2), (67484, 2)])

/-- Fully split scalar CSR row 144894, above 850571. -/
theorem row_144894 : ordinaryPi (FullData.A.row (144894 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 850571) := ⟨Elkies28.K28Z020.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144894 : Fin 149155) 850571
    Elkies28.K28Z020.datum076.translatedRoot Elkies28.K28Z020.datum077.translatedRoot Elkies28.K28Z020.datum078.translatedRoot
    Elkies28.K28Z020.datum076.exponent Elkies28.K28Z020.datum077.exponent Elkies28.K28Z020.datum078.exponent
    Elkies28.K28Z020.datum076.root Elkies28.K28Z020.datum077.root Elkies28.K28Z020.datum078.root
    67493 67494 67495
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum076 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum076 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum076 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum077 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum077 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum077 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum078 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum078 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum078 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67495, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144894) =
      [(67493, 2), (67494, 2), (67495, 2)])

/-- Fully split scalar CSR row 144895, above 850711. -/
theorem row_144895 : ordinaryPi (FullData.A.row (144895 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 850711) := ⟨Elkies28.K28Z020.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144895 : Fin 149155) 850711
    Elkies28.K28Z020.datum084.translatedRoot Elkies28.K28Z020.datum085.translatedRoot Elkies28.K28Z020.datum086.translatedRoot
    Elkies28.K28Z020.datum084.exponent Elkies28.K28Z020.datum085.exponent Elkies28.K28Z020.datum086.exponent
    Elkies28.K28Z020.datum084.root Elkies28.K28Z020.datum085.root Elkies28.K28Z020.datum086.root
    67501 67502 67503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum084 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum084 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum084 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum085 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum085 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum085 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum086 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum086 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum086 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144895) =
      [(67501, 2), (67502, 2), (67503, 2)])

/-- Fully split scalar CSR row 144896, above 850753. -/
theorem row_144896 : ordinaryPi (FullData.A.row (144896 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 850753) := ⟨Elkies28.K28Z020.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144896 : Fin 149155) 850753
    Elkies28.K28Z020.datum088.translatedRoot Elkies28.K28Z020.datum089.translatedRoot Elkies28.K28Z020.datum090.translatedRoot
    Elkies28.K28Z020.datum088.exponent Elkies28.K28Z020.datum089.exponent Elkies28.K28Z020.datum090.exponent
    Elkies28.K28Z020.datum088.root Elkies28.K28Z020.datum089.root Elkies28.K28Z020.datum090.root
    67505 67506 67507
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum088 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum088 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum088 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum089 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum089 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum089 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum090 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum090 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum090 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67507, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144896) =
      [(67505, 2), (67506, 2), (67507, 2)])

/-- Fully split scalar CSR row 144897, above 850853. -/
theorem row_144897 : ordinaryPi (FullData.A.row (144897 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 850853) := ⟨Elkies28.K28Z020.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144897 : Fin 149155) 850853
    Elkies28.K28Z020.datum093.translatedRoot Elkies28.K28Z020.datum094.translatedRoot Elkies28.K28Z020.datum095.translatedRoot
    Elkies28.K28Z020.datum093.exponent Elkies28.K28Z020.datum094.exponent Elkies28.K28Z020.datum095.exponent
    Elkies28.K28Z020.datum093.root Elkies28.K28Z020.datum094.root Elkies28.K28Z020.datum095.root
    67510 67511 67512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum093 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum093 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum093 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum094 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum094 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum094 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum095 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum095 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum095 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144897) =
      [(67510, 2), (67511, 2), (67512, 2)])

/-- Fully split scalar CSR row 144898, above 850951. -/
theorem row_144898 : ordinaryPi (FullData.A.row (144898 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 850951) := ⟨Elkies28.K28Z020.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144898 : Fin 149155) 850951
    Elkies28.K28Z020.datum098.translatedRoot Elkies28.K28Z020.datum099.translatedRoot Elkies28.K28Z020.datum100.translatedRoot
    Elkies28.K28Z020.datum098.exponent Elkies28.K28Z020.datum099.exponent Elkies28.K28Z020.datum100.exponent
    Elkies28.K28Z020.datum098.root Elkies28.K28Z020.datum099.root Elkies28.K28Z020.datum100.root
    67515 67516 67517
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum098 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum098 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum098 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum099 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum099 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum099 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum100 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum100 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum100 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67517, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144898) =
      [(67515, 2), (67516, 2), (67517, 2)])

/-- Fully split scalar CSR row 144899, above 851017. -/
theorem row_144899 : ordinaryPi (FullData.A.row (144899 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851017) := ⟨Elkies28.K28Z020.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144899 : Fin 149155) 851017
    Elkies28.K28Z020.datum103.translatedRoot Elkies28.K28Z020.datum104.translatedRoot Elkies28.K28Z020.datum105.translatedRoot
    Elkies28.K28Z020.datum103.exponent Elkies28.K28Z020.datum104.exponent Elkies28.K28Z020.datum105.exponent
    Elkies28.K28Z020.datum103.root Elkies28.K28Z020.datum104.root Elkies28.K28Z020.datum105.root
    67520 67521 67522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum103 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum103 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum103 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum104 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum104 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum104 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum105 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum105 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum105 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144899) =
      [(67520, 2), (67521, 2), (67522, 2)])

/-- Fully split scalar CSR row 144900, above 851041. -/
theorem row_144900 : ordinaryPi (FullData.A.row (144900 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851041) := ⟨Elkies28.K28Z020.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144900 : Fin 149155) 851041
    Elkies28.K28Z020.datum107.translatedRoot Elkies28.K28Z020.datum108.translatedRoot Elkies28.K28Z020.datum109.translatedRoot
    Elkies28.K28Z020.datum107.exponent Elkies28.K28Z020.datum108.exponent Elkies28.K28Z020.datum109.exponent
    Elkies28.K28Z020.datum107.root Elkies28.K28Z020.datum108.root Elkies28.K28Z020.datum109.root
    67524 67525 67526
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum107 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum107 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum107 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum108 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum108 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum108 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum109 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum109 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum109 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67526, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144900) =
      [(67524, 2), (67525, 2), (67526, 2)])

/-- Fully split scalar CSR row 144901, above 851057. -/
theorem row_144901 : ordinaryPi (FullData.A.row (144901 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851057) := ⟨Elkies28.K28Z020.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144901 : Fin 149155) 851057
    Elkies28.K28Z020.datum110.translatedRoot Elkies28.K28Z020.datum111.translatedRoot Elkies28.K28Z020.datum112.translatedRoot
    Elkies28.K28Z020.datum110.exponent Elkies28.K28Z020.datum111.exponent Elkies28.K28Z020.datum112.exponent
    Elkies28.K28Z020.datum110.root Elkies28.K28Z020.datum111.root Elkies28.K28Z020.datum112.root
    67527 67528 67529
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum110 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum110 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum110 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum111 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum111 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum111 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum112 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum112 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum112 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67529, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144901) =
      [(67527, 2), (67528, 2), (67529, 2)])

/-- Fully split scalar CSR row 144902, above 851087. -/
theorem row_144902 : ordinaryPi (FullData.A.row (144902 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851087) := ⟨Elkies28.K28Z020.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144902 : Fin 149155) 851087
    Elkies28.K28Z020.datum113.translatedRoot Elkies28.K28Z020.datum114.translatedRoot Elkies28.K28Z020.datum115.translatedRoot
    Elkies28.K28Z020.datum113.exponent Elkies28.K28Z020.datum114.exponent Elkies28.K28Z020.datum115.exponent
    Elkies28.K28Z020.datum113.root Elkies28.K28Z020.datum114.root Elkies28.K28Z020.datum115.root
    67530 67531 67532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum113 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum113 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum113 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum114 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum114 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum114 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum115 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum115 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum115 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144902) =
      [(67530, 2), (67531, 2), (67532, 2)])

/-- Fully split scalar CSR row 144903, above 851117. -/
theorem row_144903 : ordinaryPi (FullData.A.row (144903 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851117) := ⟨Elkies28.K28Z020.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144903 : Fin 149155) 851117
    Elkies28.K28Z020.datum118.translatedRoot Elkies28.K28Z020.datum119.translatedRoot Elkies28.K28Z020.datum120.translatedRoot
    Elkies28.K28Z020.datum118.exponent Elkies28.K28Z020.datum119.exponent Elkies28.K28Z020.datum120.exponent
    Elkies28.K28Z020.datum118.root Elkies28.K28Z020.datum119.root Elkies28.K28Z020.datum120.root
    67535 67536 67537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum118 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum118 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum118 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum119 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum119 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum119 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum120 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum120 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum120 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144903) =
      [(67535, 2), (67536, 2), (67537, 2)])

/-- Fully split scalar CSR row 144904, above 851159. -/
theorem row_144904 : ordinaryPi (FullData.A.row (144904 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851159) := ⟨Elkies28.K28Z020.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144904 : Fin 149155) 851159
    Elkies28.K28Z020.datum122.translatedRoot Elkies28.K28Z020.datum123.translatedRoot Elkies28.K28Z020.datum124.translatedRoot
    Elkies28.K28Z020.datum122.exponent Elkies28.K28Z020.datum123.exponent Elkies28.K28Z020.datum124.exponent
    Elkies28.K28Z020.datum122.root Elkies28.K28Z020.datum123.root Elkies28.K28Z020.datum124.root
    67539 67540 67541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum122 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum122 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum122 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum123 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum123 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum123 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum124 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum124 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum124 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144904) =
      [(67539, 2), (67540, 2), (67541, 2)])

/-- Fully split scalar CSR row 144905, above 851197. -/
theorem row_144905 : ordinaryPi (FullData.A.row (144905 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851197) := ⟨Elkies28.K28Z020.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144905 : Fin 149155) 851197
    Elkies28.K28Z020.datum127.translatedRoot Elkies28.K28Z020.datum128.translatedRoot Elkies28.K28Z020.datum129.translatedRoot
    Elkies28.K28Z020.datum127.exponent Elkies28.K28Z020.datum128.exponent Elkies28.K28Z020.datum129.exponent
    Elkies28.K28Z020.datum127.root Elkies28.K28Z020.datum128.root Elkies28.K28Z020.datum129.root
    67544 67545 67546
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum127 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum127 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum127 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum128 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum128 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum128 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum129 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum129 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum129 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67546, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144905) =
      [(67544, 2), (67545, 2), (67546, 2)])

/-- Fully split scalar CSR row 144906, above 851393. -/
theorem row_144906 : ordinaryPi (FullData.A.row (144906 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851393) := ⟨Elkies28.K28Z020.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144906 : Fin 149155) 851393
    Elkies28.K28Z020.datum138.translatedRoot Elkies28.K28Z020.datum139.translatedRoot Elkies28.K28Z020.datum140.translatedRoot
    Elkies28.K28Z020.datum138.exponent Elkies28.K28Z020.datum139.exponent Elkies28.K28Z020.datum140.exponent
    Elkies28.K28Z020.datum138.root Elkies28.K28Z020.datum139.root Elkies28.K28Z020.datum140.root
    67555 67556 67557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum138 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum138 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum138 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum139 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum139 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum139 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum140 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum140 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum140 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144906) =
      [(67555, 2), (67556, 2), (67557, 2)])

/-- Fully split scalar CSR row 144907, above 851491. -/
theorem row_144907 : ordinaryPi (FullData.A.row (144907 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851491) := ⟨Elkies28.K28Z020.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144907 : Fin 149155) 851491
    Elkies28.K28Z020.datum143.translatedRoot Elkies28.K28Z020.datum144.translatedRoot Elkies28.K28Z020.datum145.translatedRoot
    Elkies28.K28Z020.datum143.exponent Elkies28.K28Z020.datum144.exponent Elkies28.K28Z020.datum145.exponent
    Elkies28.K28Z020.datum143.root Elkies28.K28Z020.datum144.root Elkies28.K28Z020.datum145.root
    67560 67561 67562
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum143 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum143 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum143 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum144 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum144 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum144 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum145 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum145 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum145 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67562, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144907) =
      [(67560, 2), (67561, 2), (67562, 2)])

/-- Fully split scalar CSR row 144908, above 851569. -/
theorem row_144908 : ordinaryPi (FullData.A.row (144908 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851569) := ⟨Elkies28.K28Z020.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144908 : Fin 149155) 851569
    Elkies28.K28Z020.datum148.translatedRoot Elkies28.K28Z020.datum149.translatedRoot Elkies28.K28Z020.datum150.translatedRoot
    Elkies28.K28Z020.datum148.exponent Elkies28.K28Z020.datum149.exponent Elkies28.K28Z020.datum150.exponent
    Elkies28.K28Z020.datum148.root Elkies28.K28Z020.datum149.root Elkies28.K28Z020.datum150.root
    67565 67566 67567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum148 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum148 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum148 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum149 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum149 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum149 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum150 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum150 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum150 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144908) =
      [(67565, 2), (67566, 2), (67567, 2)])

/-- Fully split scalar CSR row 144909, above 851573. -/
theorem row_144909 : ordinaryPi (FullData.A.row (144909 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851573) := ⟨Elkies28.K28Z020.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144909 : Fin 149155) 851573
    Elkies28.K28Z020.datum151.translatedRoot Elkies28.K28Z020.datum152.translatedRoot Elkies28.K28Z020.datum153.translatedRoot
    Elkies28.K28Z020.datum151.exponent Elkies28.K28Z020.datum152.exponent Elkies28.K28Z020.datum153.exponent
    Elkies28.K28Z020.datum151.root Elkies28.K28Z020.datum152.root Elkies28.K28Z020.datum153.root
    67568 67569 67570
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum151 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum151 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum151 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum152 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum152 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum152 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum153 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum153 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum153 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67570, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144909) =
      [(67568, 2), (67569, 2), (67570, 2)])

/-- Fully split scalar CSR row 144910, above 851633. -/
theorem row_144910 : ordinaryPi (FullData.A.row (144910 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851633) := ⟨Elkies28.K28Z020.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144910 : Fin 149155) 851633
    Elkies28.K28Z020.datum156.translatedRoot Elkies28.K28Z020.datum157.translatedRoot Elkies28.K28Z020.datum158.translatedRoot
    Elkies28.K28Z020.datum156.exponent Elkies28.K28Z020.datum157.exponent Elkies28.K28Z020.datum158.exponent
    Elkies28.K28Z020.datum156.root Elkies28.K28Z020.datum157.root Elkies28.K28Z020.datum158.root
    67573 67574 67575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum156 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum156 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum156 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum157 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum157 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum157 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum158 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum158 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum158 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144910) =
      [(67573, 2), (67574, 2), (67575, 2)])

/-- Fully split scalar CSR row 144911, above 851639. -/
theorem row_144911 : ordinaryPi (FullData.A.row (144911 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851639) := ⟨Elkies28.K28Z020.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144911 : Fin 149155) 851639
    Elkies28.K28Z020.datum159.translatedRoot Elkies28.K28Z020.datum160.translatedRoot Elkies28.K28Z020.datum161.translatedRoot
    Elkies28.K28Z020.datum159.exponent Elkies28.K28Z020.datum160.exponent Elkies28.K28Z020.datum161.exponent
    Elkies28.K28Z020.datum159.root Elkies28.K28Z020.datum160.root Elkies28.K28Z020.datum161.root
    67576 67577 67578
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum159 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum159 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum159 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum160 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum160 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum160 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum161 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum161 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum161 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67578, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144911) =
      [(67576, 2), (67577, 2), (67578, 2)])

/-- Fully split scalar CSR row 144912, above 851677. -/
theorem row_144912 : ordinaryPi (FullData.A.row (144912 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851677) := ⟨Elkies28.K28Z020.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144912 : Fin 149155) 851677
    Elkies28.K28Z020.datum164.translatedRoot Elkies28.K28Z020.datum165.translatedRoot Elkies28.K28Z020.datum166.translatedRoot
    Elkies28.K28Z020.datum164.exponent Elkies28.K28Z020.datum165.exponent Elkies28.K28Z020.datum166.exponent
    Elkies28.K28Z020.datum164.root Elkies28.K28Z020.datum165.root Elkies28.K28Z020.datum166.root
    67581 67582 67583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum164 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum164 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum164 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum165 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum165 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum165 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum166 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum166 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum166 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144912) =
      [(67581, 2), (67582, 2), (67583, 2)])

/-- Fully split scalar CSR row 144913, above 851723. -/
theorem row_144913 : ordinaryPi (FullData.A.row (144913 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851723) := ⟨Elkies28.K28Z020.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144913 : Fin 149155) 851723
    Elkies28.K28Z020.datum167.translatedRoot Elkies28.K28Z020.datum168.translatedRoot Elkies28.K28Z020.datum169.translatedRoot
    Elkies28.K28Z020.datum167.exponent Elkies28.K28Z020.datum168.exponent Elkies28.K28Z020.datum169.exponent
    Elkies28.K28Z020.datum167.root Elkies28.K28Z020.datum168.root Elkies28.K28Z020.datum169.root
    67584 67585 67586
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum167 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum167 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum167 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum168 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum168 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum168 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum169 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum169 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum169 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67586, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144913) =
      [(67584, 2), (67585, 2), (67586, 2)])

/-- Fully split scalar CSR row 144914, above 851803. -/
theorem row_144914 : ordinaryPi (FullData.A.row (144914 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851803) := ⟨Elkies28.K28Z020.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144914 : Fin 149155) 851803
    Elkies28.K28Z020.datum172.translatedRoot Elkies28.K28Z020.datum173.translatedRoot Elkies28.K28Z020.datum174.translatedRoot
    Elkies28.K28Z020.datum172.exponent Elkies28.K28Z020.datum173.exponent Elkies28.K28Z020.datum174.exponent
    Elkies28.K28Z020.datum172.root Elkies28.K28Z020.datum173.root Elkies28.K28Z020.datum174.root
    67589 67590 67591
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum172 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum172 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum172 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum173 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum173 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum173 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum174 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum174 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum174 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67591, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144914) =
      [(67589, 2), (67590, 2), (67591, 2)])

/-- Fully split scalar CSR row 144915, above 851821. -/
theorem row_144915 : ordinaryPi (FullData.A.row (144915 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851821) := ⟨Elkies28.K28Z020.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144915 : Fin 149155) 851821
    Elkies28.K28Z020.datum176.translatedRoot Elkies28.K28Z020.datum177.translatedRoot Elkies28.K28Z020.datum178.translatedRoot
    Elkies28.K28Z020.datum176.exponent Elkies28.K28Z020.datum177.exponent Elkies28.K28Z020.datum178.exponent
    Elkies28.K28Z020.datum176.root Elkies28.K28Z020.datum177.root Elkies28.K28Z020.datum178.root
    67593 67594 67595
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum176 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum176 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum176 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum177 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum177 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum177 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum178 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum178 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum178 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67595, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144915) =
      [(67593, 2), (67594, 2), (67595, 2)])

/-- Fully split scalar CSR row 144916, above 851843. -/
theorem row_144916 : ordinaryPi (FullData.A.row (144916 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851843) := ⟨Elkies28.K28Z020.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144916 : Fin 149155) 851843
    Elkies28.K28Z020.datum180.translatedRoot Elkies28.K28Z020.datum181.translatedRoot Elkies28.K28Z020.datum182.translatedRoot
    Elkies28.K28Z020.datum180.exponent Elkies28.K28Z020.datum181.exponent Elkies28.K28Z020.datum182.exponent
    Elkies28.K28Z020.datum180.root Elkies28.K28Z020.datum181.root Elkies28.K28Z020.datum182.root
    67597 67598 67599
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum180 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum180 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum180 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum181 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum181 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum181 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum182 ∈ Elkies28.K28C337.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum182 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum182 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67599, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144916) =
      [(67597, 2), (67598, 2), (67599, 2)])

/-- Fully split scalar CSR row 144917, above 851891. -/
theorem row_144917 : ordinaryPi (FullData.A.row (144917 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 851891) := ⟨Elkies28.K28Z020.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144917 : Fin 149155) 851891
    Elkies28.K28Z020.datum184.translatedRoot Elkies28.K28Z020.datum185.translatedRoot Elkies28.K28Z020.datum186.translatedRoot
    Elkies28.K28Z020.datum184.exponent Elkies28.K28Z020.datum185.exponent Elkies28.K28Z020.datum186.exponent
    Elkies28.K28Z020.datum184.root Elkies28.K28Z020.datum185.root Elkies28.K28Z020.datum186.root
    67601 67602 67603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum184 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum184 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum184 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum185 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum185 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum185 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum186 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum186 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum186 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144917) =
      [(67601, 2), (67602, 2), (67603, 2)])

/-- Fully split scalar CSR row 144918, above 852143. -/
theorem row_144918 : ordinaryPi (FullData.A.row (144918 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 852143) := ⟨Elkies28.K28Z020.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144918 : Fin 149155) 852143
    Elkies28.K28Z020.datum194.translatedRoot Elkies28.K28Z020.datum195.translatedRoot Elkies28.K28Z020.datum196.translatedRoot
    Elkies28.K28Z020.datum194.exponent Elkies28.K28Z020.datum195.exponent Elkies28.K28Z020.datum196.exponent
    Elkies28.K28Z020.datum194.root Elkies28.K28Z020.datum195.root Elkies28.K28Z020.datum196.root
    67611 67612 67613
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum194 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum194 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum194 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum195 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum195 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum195 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum196 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum196 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum196 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67613, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144918) =
      [(67611, 2), (67612, 2), (67613, 2)])

/-- Fully split scalar CSR row 144919, above 852149. -/
theorem row_144919 : ordinaryPi (FullData.A.row (144919 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 852149) := ⟨Elkies28.K28Z020.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144919 : Fin 149155) 852149
    Elkies28.K28Z020.datum197.translatedRoot Elkies28.K28Z020.datum198.translatedRoot Elkies28.K28Z020.datum199.translatedRoot
    Elkies28.K28Z020.datum197.exponent Elkies28.K28Z020.datum198.exponent Elkies28.K28Z020.datum199.exponent
    Elkies28.K28Z020.datum197.root Elkies28.K28Z020.datum198.root Elkies28.K28Z020.datum199.root
    67614 67615 67616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum197 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum197 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum197 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum198 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum198 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum198 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum199 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum199 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum199 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144919) =
      [(67614, 2), (67615, 2), (67616, 2)])

/-- Fully split scalar CSR row 144920, above 852191. -/
theorem row_144920 : ordinaryPi (FullData.A.row (144920 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 852191) := ⟨Elkies28.K28Z020.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144920 : Fin 149155) 852191
    Elkies28.K28Z020.datum201.translatedRoot Elkies28.K28Z020.datum202.translatedRoot Elkies28.K28Z020.datum203.translatedRoot
    Elkies28.K28Z020.datum201.exponent Elkies28.K28Z020.datum202.exponent Elkies28.K28Z020.datum203.exponent
    Elkies28.K28Z020.datum201.root Elkies28.K28Z020.datum202.root Elkies28.K28Z020.datum203.root
    67618 67619 67620
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum201 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum201 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum201 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum202 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum202 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum202 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum203 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum203 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum203 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67620, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144920) =
      [(67618, 2), (67619, 2), (67620, 2)])

/-- Fully split scalar CSR row 144921, above 852197. -/
theorem row_144921 : ordinaryPi (FullData.A.row (144921 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 852197) := ⟨Elkies28.K28Z020.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144921 : Fin 149155) 852197
    Elkies28.K28Z020.datum204.translatedRoot Elkies28.K28Z020.datum205.translatedRoot Elkies28.K28Z020.datum206.translatedRoot
    Elkies28.K28Z020.datum204.exponent Elkies28.K28Z020.datum205.exponent Elkies28.K28Z020.datum206.exponent
    Elkies28.K28Z020.datum204.root Elkies28.K28Z020.datum205.root Elkies28.K28Z020.datum206.root
    67621 67622 67623
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum204 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum204 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum204 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum205 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum205 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum205 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum206 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum206 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum206 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67623, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144921) =
      [(67621, 2), (67622, 2), (67623, 2)])

/-- Fully split scalar CSR row 144922, above 852233. -/
theorem row_144922 : ordinaryPi (FullData.A.row (144922 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 852233) := ⟨Elkies28.K28Z020.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144922 : Fin 149155) 852233
    Elkies28.K28Z020.datum209.translatedRoot Elkies28.K28Z020.datum210.translatedRoot Elkies28.K28Z020.datum211.translatedRoot
    Elkies28.K28Z020.datum209.exponent Elkies28.K28Z020.datum210.exponent Elkies28.K28Z020.datum211.exponent
    Elkies28.K28Z020.datum209.root Elkies28.K28Z020.datum210.root Elkies28.K28Z020.datum211.root
    67626 67627 67628
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum209 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum209 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum209 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum210 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum210 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum210 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum211 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum211 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum211 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67628, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144922) =
      [(67626, 2), (67627, 2), (67628, 2)])

/-- Fully split scalar CSR row 144923, above 852287. -/
theorem row_144923 : ordinaryPi (FullData.A.row (144923 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 852287) := ⟨Elkies28.K28Z020.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144923 : Fin 149155) 852287
    Elkies28.K28Z020.datum214.translatedRoot Elkies28.K28Z020.datum215.translatedRoot Elkies28.K28Z020.datum216.translatedRoot
    Elkies28.K28Z020.datum214.exponent Elkies28.K28Z020.datum215.exponent Elkies28.K28Z020.datum216.exponent
    Elkies28.K28Z020.datum214.root Elkies28.K28Z020.datum215.root Elkies28.K28Z020.datum216.root
    67631 67632 67633
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum214 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum214 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum214 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum215 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum215 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum215 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum216 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum216 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum216 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67633, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144923) =
      [(67631, 2), (67632, 2), (67633, 2)])

/-- Fully split scalar CSR row 144924, above 852409. -/
theorem row_144924 : ordinaryPi (FullData.A.row (144924 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 852409) := ⟨Elkies28.K28Z020.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144924 : Fin 149155) 852409
    Elkies28.K28Z020.datum221.translatedRoot Elkies28.K28Z020.datum222.translatedRoot Elkies28.K28Z020.datum223.translatedRoot
    Elkies28.K28Z020.datum221.exponent Elkies28.K28Z020.datum222.exponent Elkies28.K28Z020.datum223.exponent
    Elkies28.K28Z020.datum221.root Elkies28.K28Z020.datum222.root Elkies28.K28Z020.datum223.root
    67638 67639 67640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum221 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum221 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum221 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum222 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum222 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum222 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum223 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum223 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum223 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144924) =
      [(67638, 2), (67639, 2), (67640, 2)])

/-- Fully split scalar CSR row 144925, above 852569. -/
theorem row_144925 : ordinaryPi (FullData.A.row (144925 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 852569) := ⟨Elkies28.K28Z020.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144925 : Fin 149155) 852569
    Elkies28.K28Z020.datum227.translatedRoot Elkies28.K28Z020.datum228.translatedRoot Elkies28.K28Z020.datum229.translatedRoot
    Elkies28.K28Z020.datum227.exponent Elkies28.K28Z020.datum228.exponent Elkies28.K28Z020.datum229.exponent
    Elkies28.K28Z020.datum227.root Elkies28.K28Z020.datum228.root Elkies28.K28Z020.datum229.root
    67644 67645 67646
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum227 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum227 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum227 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum228 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum228 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum228 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum229 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum229 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum229 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67646, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144925) =
      [(67644, 2), (67645, 2), (67646, 2)])

/-- Fully split scalar CSR row 144926, above 852581. -/
theorem row_144926 : ordinaryPi (FullData.A.row (144926 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 852581) := ⟨Elkies28.K28Z020.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144926 : Fin 149155) 852581
    Elkies28.K28Z020.datum230.translatedRoot Elkies28.K28Z020.datum231.translatedRoot Elkies28.K28Z020.datum232.translatedRoot
    Elkies28.K28Z020.datum230.exponent Elkies28.K28Z020.datum231.exponent Elkies28.K28Z020.datum232.exponent
    Elkies28.K28Z020.datum230.root Elkies28.K28Z020.datum231.root Elkies28.K28Z020.datum232.root
    67647 67648 67649
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum230 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum230 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum230 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum231 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum231 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum231 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum232 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum232 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum232 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67649, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144926) =
      [(67647, 2), (67648, 2), (67649, 2)])

/-- Fully split scalar CSR row 144927, above 852769. -/
theorem row_144927 : ordinaryPi (FullData.A.row (144927 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 852769) := ⟨Elkies28.K28Z020.datum240.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144927 : Fin 149155) 852769
    Elkies28.K28Z020.datum240.translatedRoot Elkies28.K28Z020.datum241.translatedRoot Elkies28.K28Z020.datum242.translatedRoot
    Elkies28.K28Z020.datum240.exponent Elkies28.K28Z020.datum241.exponent Elkies28.K28Z020.datum242.exponent
    Elkies28.K28Z020.datum240.root Elkies28.K28Z020.datum241.root Elkies28.K28Z020.datum242.root
    67657 67658 67659
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum240 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum240 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum240 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum241 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum241 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum241 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum242 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum242 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum242 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67659, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144927) =
      [(67657, 2), (67658, 2), (67659, 2)])

/-- Fully split scalar CSR row 144928, above 852847. -/
theorem row_144928 : ordinaryPi (FullData.A.row (144928 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 852847) := ⟨Elkies28.K28Z020.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144928 : Fin 149155) 852847
    Elkies28.K28Z020.datum244.translatedRoot Elkies28.K28Z020.datum245.translatedRoot Elkies28.K28Z020.datum246.translatedRoot
    Elkies28.K28Z020.datum244.exponent Elkies28.K28Z020.datum245.exponent Elkies28.K28Z020.datum246.exponent
    Elkies28.K28Z020.datum244.root Elkies28.K28Z020.datum245.root Elkies28.K28Z020.datum246.root
    67661 67662 67663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum244 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum244 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum244 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum245 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum245 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum245 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum246 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum246 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum246 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144928) =
      [(67661, 2), (67662, 2), (67663, 2)])

/-- Fully split scalar CSR row 144929, above 852851. -/
theorem row_144929 : ordinaryPi (FullData.A.row (144929 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 852851) := ⟨Elkies28.K28Z020.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144929 : Fin 149155) 852851
    Elkies28.K28Z020.datum247.translatedRoot Elkies28.K28Z020.datum248.translatedRoot Elkies28.K28Z020.datum249.translatedRoot
    Elkies28.K28Z020.datum247.exponent Elkies28.K28Z020.datum248.exponent Elkies28.K28Z020.datum249.exponent
    Elkies28.K28Z020.datum247.root Elkies28.K28Z020.datum248.root Elkies28.K28Z020.datum249.root
    67664 67665 67666
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum247 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum247 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum247 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum248 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum248 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum248 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum249 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum249 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum249 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67666, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144929) =
      [(67664, 2), (67665, 2), (67666, 2)])

/-- Fully split scalar CSR row 144930, above 852871. -/
theorem row_144930 : ordinaryPi (FullData.A.row (144930 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 852871) := ⟨Elkies28.K28Z020.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144930 : Fin 149155) 852871
    Elkies28.K28Z020.datum250.translatedRoot Elkies28.K28Z020.datum251.translatedRoot Elkies28.K28Z020.datum252.translatedRoot
    Elkies28.K28Z020.datum250.exponent Elkies28.K28Z020.datum251.exponent Elkies28.K28Z020.datum252.exponent
    Elkies28.K28Z020.datum250.root Elkies28.K28Z020.datum251.root Elkies28.K28Z020.datum252.root
    67667 67668 67669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum250 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum250 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum250 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum251 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum251 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum251 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum252 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum252 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum252 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144930) =
      [(67667, 2), (67668, 2), (67669, 2)])

/-- Fully split scalar CSR row 144931, above 852997. -/
theorem row_144931 : ordinaryPi (FullData.A.row (144931 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 852997) := ⟨Elkies28.K28Z020.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144931 : Fin 149155) 852997
    Elkies28.K28Z020.datum259.translatedRoot Elkies28.K28Z020.datum260.translatedRoot Elkies28.K28Z020.datum261.translatedRoot
    Elkies28.K28Z020.datum259.exponent Elkies28.K28Z020.datum260.exponent Elkies28.K28Z020.datum261.exponent
    Elkies28.K28Z020.datum259.root Elkies28.K28Z020.datum260.root Elkies28.K28Z020.datum261.root
    67676 67677 67678
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum259 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum259 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum259 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum260 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum260 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum260 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum261 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum261 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum261 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67678, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144931) =
      [(67676, 2), (67677, 2), (67678, 2)])

/-- Fully split scalar CSR row 144932, above 853031. -/
theorem row_144932 : ordinaryPi (FullData.A.row (144932 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 853031) := ⟨Elkies28.K28Z020.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144932 : Fin 149155) 853031
    Elkies28.K28Z020.datum262.translatedRoot Elkies28.K28Z020.datum263.translatedRoot Elkies28.K28Z020.datum264.translatedRoot
    Elkies28.K28Z020.datum262.exponent Elkies28.K28Z020.datum263.exponent Elkies28.K28Z020.datum264.exponent
    Elkies28.K28Z020.datum262.root Elkies28.K28Z020.datum263.root Elkies28.K28Z020.datum264.root
    67679 67680 67681
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum262 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum262 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum262 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum263 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum263 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum263 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum264 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum264 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum264 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67681, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144932) =
      [(67679, 2), (67680, 2), (67681, 2)])

/-- Fully split scalar CSR row 144933, above 853319. -/
theorem row_144933 : ordinaryPi (FullData.A.row (144933 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 853319) := ⟨Elkies28.K28Z020.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144933 : Fin 149155) 853319
    Elkies28.K28Z020.datum274.translatedRoot Elkies28.K28Z020.datum275.translatedRoot Elkies28.K28Z020.datum276.translatedRoot
    Elkies28.K28Z020.datum274.exponent Elkies28.K28Z020.datum275.exponent Elkies28.K28Z020.datum276.exponent
    Elkies28.K28Z020.datum274.root Elkies28.K28Z020.datum275.root Elkies28.K28Z020.datum276.root
    67691 67692 67693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum274 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum274 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum274 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum275 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum275 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum275 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum276 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum276 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum276 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144933) =
      [(67691, 2), (67692, 2), (67693, 2)])

/-- Fully split scalar CSR row 144934, above 853547. -/
theorem row_144934 : ordinaryPi (FullData.A.row (144934 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 853547) := ⟨Elkies28.K28Z020.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144934 : Fin 149155) 853547
    Elkies28.K28Z020.datum282.translatedRoot Elkies28.K28Z020.datum283.translatedRoot Elkies28.K28Z020.datum284.translatedRoot
    Elkies28.K28Z020.datum282.exponent Elkies28.K28Z020.datum283.exponent Elkies28.K28Z020.datum284.exponent
    Elkies28.K28Z020.datum282.root Elkies28.K28Z020.datum283.root Elkies28.K28Z020.datum284.root
    67699 67700 67701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum282 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum282 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum282 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum283 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum283 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum283 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum284 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum284 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum284 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144934) =
      [(67699, 2), (67700, 2), (67701, 2)])

/-- Fully split scalar CSR row 144935, above 853637. -/
theorem row_144935 : ordinaryPi (FullData.A.row (144935 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 853637) := ⟨Elkies28.K28Z020.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144935 : Fin 149155) 853637
    Elkies28.K28Z020.datum286.translatedRoot Elkies28.K28Z020.datum287.translatedRoot Elkies28.K28Z020.datum288.translatedRoot
    Elkies28.K28Z020.datum286.exponent Elkies28.K28Z020.datum287.exponent Elkies28.K28Z020.datum288.exponent
    Elkies28.K28Z020.datum286.root Elkies28.K28Z020.datum287.root Elkies28.K28Z020.datum288.root
    67703 67704 67705
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum286 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum286 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum286 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum287 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum287 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum287 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum288 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum288 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum288 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67705, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144935) =
      [(67703, 2), (67704, 2), (67705, 2)])

/-- Fully split scalar CSR row 144936, above 853739. -/
theorem row_144936 : ordinaryPi (FullData.A.row (144936 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 853739) := ⟨Elkies28.K28Z020.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144936 : Fin 149155) 853739
    Elkies28.K28Z020.datum292.translatedRoot Elkies28.K28Z020.datum293.translatedRoot Elkies28.K28Z020.datum294.translatedRoot
    Elkies28.K28Z020.datum292.exponent Elkies28.K28Z020.datum293.exponent Elkies28.K28Z020.datum294.exponent
    Elkies28.K28Z020.datum292.root Elkies28.K28Z020.datum293.root Elkies28.K28Z020.datum294.root
    67709 67710 67711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum292 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum292 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum292 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum293 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum293 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum293 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum294 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum294 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum294 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144936) =
      [(67709, 2), (67710, 2), (67711, 2)])

/-- Fully split scalar CSR row 144937, above 853901. -/
theorem row_144937 : ordinaryPi (FullData.A.row (144937 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 853901) := ⟨Elkies28.K28Z020.datum302.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144937 : Fin 149155) 853901
    Elkies28.K28Z020.datum302.translatedRoot Elkies28.K28Z020.datum303.translatedRoot Elkies28.K28Z020.datum304.translatedRoot
    Elkies28.K28Z020.datum302.exponent Elkies28.K28Z020.datum303.exponent Elkies28.K28Z020.datum304.exponent
    Elkies28.K28Z020.datum302.root Elkies28.K28Z020.datum303.root Elkies28.K28Z020.datum304.root
    67719 67720 67721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum302 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum302 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum302 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum303 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum303 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum303 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum304 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum304 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum304 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144937) =
      [(67719, 2), (67720, 2), (67721, 2)])

/-- Fully split scalar CSR row 144938, above 853903. -/
theorem row_144938 : ordinaryPi (FullData.A.row (144938 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 853903) := ⟨Elkies28.K28Z020.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144938 : Fin 149155) 853903
    Elkies28.K28Z020.datum305.translatedRoot Elkies28.K28Z020.datum306.translatedRoot Elkies28.K28Z020.datum307.translatedRoot
    Elkies28.K28Z020.datum305.exponent Elkies28.K28Z020.datum306.exponent Elkies28.K28Z020.datum307.exponent
    Elkies28.K28Z020.datum305.root Elkies28.K28Z020.datum306.root Elkies28.K28Z020.datum307.root
    67722 67723 67724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum305 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum305 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum305 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum306 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum306 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum306 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum307 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum307 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum307 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144938) =
      [(67722, 2), (67723, 2), (67724, 2)])

/-- Fully split scalar CSR row 144939, above 854053. -/
theorem row_144939 : ordinaryPi (FullData.A.row (144939 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 854053) := ⟨Elkies28.K28Z020.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144939 : Fin 149155) 854053
    Elkies28.K28Z020.datum313.translatedRoot Elkies28.K28Z020.datum314.translatedRoot Elkies28.K28Z020.datum315.translatedRoot
    Elkies28.K28Z020.datum313.exponent Elkies28.K28Z020.datum314.exponent Elkies28.K28Z020.datum315.exponent
    Elkies28.K28Z020.datum313.root Elkies28.K28Z020.datum314.root Elkies28.K28Z020.datum315.root
    67730 67731 67732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum313 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum313 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum313 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum314 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum314 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum314 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum315 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum315 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum315 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144939) =
      [(67730, 2), (67731, 2), (67732, 2)])

/-- Fully split scalar CSR row 144940, above 854089. -/
theorem row_144940 : ordinaryPi (FullData.A.row (144940 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 854089) := ⟨Elkies28.K28Z020.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144940 : Fin 149155) 854089
    Elkies28.K28Z020.datum317.translatedRoot Elkies28.K28Z020.datum318.translatedRoot Elkies28.K28Z020.datum319.translatedRoot
    Elkies28.K28Z020.datum317.exponent Elkies28.K28Z020.datum318.exponent Elkies28.K28Z020.datum319.exponent
    Elkies28.K28Z020.datum317.root Elkies28.K28Z020.datum318.root Elkies28.K28Z020.datum319.root
    67734 67735 67736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum317 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum317 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum317 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum318 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum318 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum318 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum319 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum319 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum319 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144940) =
      [(67734, 2), (67735, 2), (67736, 2)])

/-- Fully split scalar CSR row 144941, above 854111. -/
theorem row_144941 : ordinaryPi (FullData.A.row (144941 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 854111) := ⟨Elkies28.K28Z020.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144941 : Fin 149155) 854111
    Elkies28.K28Z020.datum321.translatedRoot Elkies28.K28Z020.datum322.translatedRoot Elkies28.K28Z020.datum323.translatedRoot
    Elkies28.K28Z020.datum321.exponent Elkies28.K28Z020.datum322.exponent Elkies28.K28Z020.datum323.exponent
    Elkies28.K28Z020.datum321.root Elkies28.K28Z020.datum322.root Elkies28.K28Z020.datum323.root
    67738 67739 67740
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum321 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum321 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum321 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum322 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum322 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum322 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum323 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum323 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum323 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67740, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144941) =
      [(67738, 2), (67739, 2), (67740, 2)])

/-- Fully split scalar CSR row 144942, above 854123. -/
theorem row_144942 : ordinaryPi (FullData.A.row (144942 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 854123) := ⟨Elkies28.K28Z020.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144942 : Fin 149155) 854123
    Elkies28.K28Z020.datum324.translatedRoot Elkies28.K28Z020.datum325.translatedRoot Elkies28.K28Z020.datum326.translatedRoot
    Elkies28.K28Z020.datum324.exponent Elkies28.K28Z020.datum325.exponent Elkies28.K28Z020.datum326.exponent
    Elkies28.K28Z020.datum324.root Elkies28.K28Z020.datum325.root Elkies28.K28Z020.datum326.root
    67741 67742 67743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum324 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum324 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum324 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum325 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum325 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum325 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum326 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum326 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum326 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144942) =
      [(67741, 2), (67742, 2), (67743, 2)])

/-- Fully split scalar CSR row 144943, above 854303. -/
theorem row_144943 : ordinaryPi (FullData.A.row (144943 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 854303) := ⟨Elkies28.K28Z020.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144943 : Fin 149155) 854303
    Elkies28.K28Z020.datum333.translatedRoot Elkies28.K28Z020.datum334.translatedRoot Elkies28.K28Z020.datum335.translatedRoot
    Elkies28.K28Z020.datum333.exponent Elkies28.K28Z020.datum334.exponent Elkies28.K28Z020.datum335.exponent
    Elkies28.K28Z020.datum333.root Elkies28.K28Z020.datum334.root Elkies28.K28Z020.datum335.root
    67750 67751 67752
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum333 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum333 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum333 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum334 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum334 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum334 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum335 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum335 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum335 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67752, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144943) =
      [(67750, 2), (67751, 2), (67752, 2)])

/-- Fully split scalar CSR row 144944, above 854407. -/
theorem row_144944 : ordinaryPi (FullData.A.row (144944 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 854407) := ⟨Elkies28.K28Z020.datum341.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144944 : Fin 149155) 854407
    Elkies28.K28Z020.datum341.translatedRoot Elkies28.K28Z020.datum342.translatedRoot Elkies28.K28Z020.datum343.translatedRoot
    Elkies28.K28Z020.datum341.exponent Elkies28.K28Z020.datum342.exponent Elkies28.K28Z020.datum343.exponent
    Elkies28.K28Z020.datum341.root Elkies28.K28Z020.datum342.root Elkies28.K28Z020.datum343.root
    67758 67759 67760
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum341 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum341 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum341 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum342 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum342 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum342 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum343 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum343 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum343 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67760, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144944) =
      [(67758, 2), (67759, 2), (67760, 2)])

/-- Fully split scalar CSR row 144945, above 854423. -/
theorem row_144945 : ordinaryPi (FullData.A.row (144945 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 854423) := ⟨Elkies28.K28Z020.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144945 : Fin 149155) 854423
    Elkies28.K28Z020.datum344.translatedRoot Elkies28.K28Z020.datum345.translatedRoot Elkies28.K28Z020.datum346.translatedRoot
    Elkies28.K28Z020.datum344.exponent Elkies28.K28Z020.datum345.exponent Elkies28.K28Z020.datum346.exponent
    Elkies28.K28Z020.datum344.root Elkies28.K28Z020.datum345.root Elkies28.K28Z020.datum346.root
    67761 67762 67763
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum344 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum344 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum344 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum345 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum345 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum345 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum346 ∈ Elkies28.K28C338.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum346 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum346 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67763, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144945) =
      [(67761, 2), (67762, 2), (67763, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
